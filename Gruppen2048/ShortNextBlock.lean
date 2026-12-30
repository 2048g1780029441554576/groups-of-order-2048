module
public import Mathlib.Data.Nat.Bitwise

/-! Gemeinsame Ausschlussprüfung für Erweiterungen mit zwei Hauptmarken.
Eine Spalte besteht aus der Obstruktion und den beiden Marken.
Der Spaltenraum darf beliebig groß sein. Der Prüfer eliminiert nur die
erste Komponente und zertifiziert eine lineare Abhängigkeit im Kern. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.PC.ShortNextBlock
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

abbrev Col := ℕ × ℕ × ℕ

def join (a b : Col) : Col :=
  (a.1 ^^^ b.1, a.2.1 ^^^ b.2.1, a.2.2 ^^^ b.2.2)

/-- Alle Teilsummen, mit freier Wahl an jeder Stelle. -/
inductive Span : List Col → Col → Prop
  | nil : Span [] (0,0,0)
  | skip {a b : Col} {as : List Col} : Span as b → Span (a :: as) b
  | take {a b : Col} {as : List Col} : Span as b → Span (a :: as) (join a b)

inductive Cut where
  | left
  | right
  | same
  | line (l : ℕ)

def Cut.ok : Cut → Col → Bool
  | .left, u => u.2.1 == 0
  | .right, u => u.2.2 == 0
  | .same, u => u.2.1 == u.2.2
  | .line l, u => (u.2.1 == 0 || u.2.1 == l) && (u.2.2 == 0 || u.2.2 == l)

private theorem line_xor {x y l : ℕ} (a : x = 0 ∨ x = l) (b : y = 0 ∨ y = l) :
    x ^^^ y = 0 ∨ x ^^^ y = l := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> simp

theorem Cut.closed {c : Cut} {a b : Col} (h : c.ok a) (k : c.ok b) :
    c.ok (join a b) := by
  cases c <;> simp [Cut.ok, join] at h k ⊢
  · rw [h, k]; simp
  · rw [h, k]; simp
  · rw [h, k]
  · exact ⟨line_xor h.1 k.1, line_xor h.2 k.2⟩

theorem Cut.not_free {c : Cut} {x y : ℕ} (h : c.ok (0,x,y)) :
    x = 0 ∨ y = 0 ∨ x = y := by
  cases c <;> simp [Cut.ok] at h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · rcases h with ⟨hx | hx, hy | hy⟩ <;> simp [hx,hy]

def clearAt (p : Col) (j : ℕ) (u : Col) : Col :=
  if u.1.testBit j then join p u else u

private theorem swap_xor (x y z : ℕ) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← Nat.xor_assoc, Nat.xor_comm x y, Nat.xor_assoc]

private theorem cancel_xor (x y : ℕ) : x ^^^ (x ^^^ y) = y := by
  rw [← Nat.xor_assoc]; simp

theorem clear_join (p : Col) (j : ℕ) (u v : Col) :
    clearAt p j (join u v) = join (clearAt p j u) (clearAt p j v) := by
  unfold clearAt
  have hh : (join u v).1.testBit j = (u.1.testBit j ^^ v.1.testBit j) := by
    simp [join, Nat.testBit_xor]
  rw [hh]
  cases u.1.testBit j <;> cases v.1.testBit j <;>
    simp [join, swap_xor, Nat.xor_comm, cancel_xor]

theorem Span.clear {as : List Col} {u : Col} (h : Span as u) (p : Col) (j : ℕ) :
    Span (as.map (clearAt p j)) (clearAt p j u) := by
  induction h with
  | nil => simpa [clearAt] using Span.nil
  | skip _ ih => exact .skip ih
  | take _ ih =>
    rw [clear_join, List.map_cons]
    exact .take ih

def check (c : Cut) : ℕ → List Col → Bool
  | 0, as => as.isEmpty
  | _+1, [] => true
  | n+1, p :: as =>
    if p.1 == 0 then c.ok p && check c n as
    else
      let j := p.1.log2
      p.1.testBit j && check c n (as.map (clearAt p j))

theorem check_sound {c : Cut} {n : ℕ} {as : List Col} (hc : check c n as = true)
    {u : Col} (h : Span as u) (hz : u.1 = 0) : c.ok u := by
  induction n generalizing as u with
  | zero =>
    cases h with
    | nil => cases c <;> simp [Cut.ok]
    | skip => simp [check] at hc
    | take => simp [check] at hc
  | succ n ih =>
    cases as with
    | nil => cases h; cases c <;> simp [Cut.ok]
    | cons p as =>
      rw [check] at hc
      split at hc
      · rename_i h0
        have h0' : p.1 = 0 := by simpa using h0
        obtain ⟨hp, ht⟩ := Bool.and_eq_true _ _ |>.mp hc
        cases h with
        | skip hs => exact ih ht hs hz
        | take hs =>
          apply Cut.closed hp
          exact ih ht hs (by simpa [join,h0'] using hz)
      · obtain ⟨hb, ht⟩ := Bool.and_eq_true _ _ |>.mp hc
        have he : clearAt p p.1.log2 u = u := by simp [clearAt,hz]
        have h' := h.clear p p.1.log2
        have hp : clearAt p p.1.log2 p = (0,0,0) := by simp [clearAt,hb,join]
        rw [List.map_cons, he, hp] at h'
        cases h' with
        | skip hs => exact ih ht hs hz
        | take hs =>
          simp [join] at hz ⊢
          exact ih ht hs hz

def Blocked (as : List Col) : Prop :=
  ∀ x y, Span as (0,x,y) → x = 0 ∨ y = 0 ∨ x = y

theorem blocked_of_check {as : List Col} {c : Cut} (hc : check c as.length as = true) :
    Blocked as := fun _ _ h => Cut.not_free (check_sound hc h rfl)

#print axioms check_sound
#print axioms blocked_of_check
end Gruppen2048.PC.ShortNextBlock
