module

public import Gruppen2048.PcBasisOrbit

/-!
# Ordnungszertifikate für Basen beliebigen Ranges

Einer Maskenliste wird die Summe der siebten Potenzen ihrer Einträge als
Schlüssel zugeordnet. Dieser Schlüssel hängt nicht von der Reihenfolge ab.
Liegt eine doppelfreie Liste mit `2^k - 1` Einträgen in der Menge der
nichtleeren Teilsummen einer guten Basis, so stimmt sie bis auf die
Reihenfolge mit dieser überein und besitzt denselben Schlüssel. Eine einzige
Schranke je Bahn schließt daher alle Basen mit größerem Schlüssel aus.
Die Injektivität des Schlüssels wird dafür nicht benötigt.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Von der Reihenfolge unabhängiger Schlüssel einer Maskenliste. -/
def setKey (s : List ℕ) := (s.map (fun x => x ^ 7)).sum

/-- Schlüssel der nichtleeren Teilsummen einer Basis. -/
def rankKey (bs : List ℕ) := setKey (combos bs).tail

/-- Prüft Länge, Doppelfreiheit und Schlüsselschranke einer Maskenliste. -/
def inBound (k : ℕ) (bs s : List ℕ) : Bool :=
  decide (s.length + 1 = 2 ^ k) && decide s.Nodup && decide (setKey s ≤ rankKey bs)

/-- Der Schlüssel einer um einen Eintrag verlängerten Liste. -/
theorem setKey_cons (x : ℕ) (s : List ℕ) :
    setKey (x :: s) = x ^ 7 + setKey s := by
  simp only [setKey, List.map_cons, List.sum_cons]

/-- Der Schlüssel ist unter Umordnungen invariant. -/
theorem setKey_perm {s t : List ℕ} (h : s.Perm t) : setKey s = setKey t := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [setKey_cons, setKey_cons, ih]
  | swap x y l =>
    simp only [setKey_cons]
    exact Nat.add_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Eine doppelfreie Liste, die in einer höchstens gleich langen Liste
enthalten ist, stimmt mit dieser bis auf die Reihenfolge überein. -/
theorem perm_of_nodup_of_subset {s t : List ℕ} (hs : s.Nodup)
    (hsub : ∀ x ∈ s, x ∈ t) (hl : t.length ≤ s.length) : s.Perm t := by
  induction s generalizing t with
  | nil =>
    have ht : t = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst ht
    exact List.Perm.refl _
  | cons a s ih =>
    obtain ⟨ha,hs'⟩ := List.nodup_cons.mp hs
    have hat : a ∈ t := hsub a (List.mem_cons.mpr (Or.inl rfl))
    -- Der Kopf wird aus der größeren Liste entfernt.
    have hp : t.Perm (a :: t.erase a) := List.perm_cons_erase hat
    have hlen : t.length = (t.erase a).length + 1 := hp.length_eq
    have hsub' : ∀ x ∈ s, x ∈ t.erase a := by
      intro x hx
      have hxt : x ∈ a :: t.erase a :=
        hp.mem_iff.mp (hsub x (List.mem_cons.mpr (Or.inr hx)))
      rcases List.mem_cons.mp hxt with he | hm
      · have has : a ∈ s := by
          rw [← he]
          exact hx
        exact absurd has ha
      · exact hm
    have hl₁ : t.length ≤ s.length + 1 := hl
    have hl' : (t.erase a).length ≤ s.length := by omega
    exact ((ih hs' hsub' hl').cons a).trans hp.symm

/-- Beschreibung der Schrankenprüfung. -/
theorem inBound_iff {k : ℕ} {bs s : List ℕ} :
    inBound k bs s = true ↔
      (s.length + 1 = 2 ^ k ∧ s.Nodup) ∧ setKey s ≤ rankKey bs := by
  simp only [inBound, Bool.and_eq_true, decide_eq_true_eq]

/-- Eine Schranke für die Schlüssel einer Bahn schließt jede gute Basis
mit größerem Schlüssel aus dieser Bahn aus. -/
theorem avoids_of_rank {ts : List Mark.Lines} {bs ds vs : List ℕ} {k : ℕ}
    (ht : ts.all (inBound k bs) = true) (hd : GoodBasis k vs ds)
    (hle : rankKey bs < rankKey ds) : Mark.avoids ts ds = true := by
  unfold Mark.avoids
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨⟨hlen,hnd⟩,hkey⟩ := inBound_iff.mp (List.all_eq_true.mp ht s hs)
  have hq : (s.all ((combos ds).tail.contains ·)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hall
    have hsub : ∀ x ∈ s, x ∈ (combos ds).tail := by
      intro x hx
      have hx' := List.all_eq_true.mp hall x hx
      exact List.contains_iff_mem.mp hx'
    -- Beide Listen haben dieselbe Länge.
    have hl : (combos ds).tail.length = s.length :=
      Nat.add_right_cancel (hd.tail_length.trans hlen.symm)
    -- Gleiche Mengen ergeben gleiche Schlüssel, im Widerspruch zur Schranke.
    have he : setKey s = rankKey ds :=
      setKey_perm (perm_of_nodup_of_subset hnd hsub (Nat.le_of_eq hl))
    rw [he] at hkey
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hle hkey)
  have hf := congrArg (fun x : Bool => !x) hq
  exact hf

/-- Prüft nur benachbarte Schlüssel auf strenges Wachstum. -/
def rankCheck : List (List ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: bs => decide (rankKey a < rankKey b) && rankCheck (b::bs)

/-- Die Prüfung vererbt sich auf den Rest der Liste. -/
theorem rankCheck_tail {a : List ℕ} {rows : List (List ℕ)}
    (h : rankCheck (a :: rows) = true) : rankCheck rows = true := by
  cases rows with
  | nil => simp [rankCheck]
  | cons c rows =>
    simp only [rankCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2

/-- Der erste Schlüssel ist kleiner als alle folgenden. -/
theorem rankCheck_head {a : List ℕ} {rows : List (List ℕ)}
    (h : rankCheck (a :: rows) = true) :
    ∀ b ∈ rows, rankKey a < rankKey b := by
  induction rows generalizing a with
  | nil =>
    intro b hb
    cases hb
  | cons c rows ih =>
    simp only [rankCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h₁,h₂⟩ := h
    intro b hb
    rcases List.mem_cons.mp hb with he | hb'
    · rw [he]
      exact h₁
    · exact Nat.lt_trans h₁ (ih h₂ b hb')

/-- Der Vergleich benachbarter Schlüssel ordnet bereits alle Paare. -/
theorem rankCheck_pairwise {rows : List (List ℕ)} (h : rankCheck rows = true) :
    rows.Pairwise (fun a b => rankKey a < rankKey b) := by
  induction rows with
  | nil => exact List.Pairwise.nil
  | cons a rows ih =>
    exact List.pairwise_cons.mpr ⟨rankCheck_head h,ih (rankCheck_tail h)⟩

/-- Prüft je Bahn die Basis des Vertreters, die Abgeschlossenheit der
Maskenmengen und eine einzige Schlüsselschranke. -/
def orbitBound (k : ℕ) (vs : List ℕ) (as : Mark.LineTable)
    (o : List ℕ × List Mark.Lines) : Bool :=
  decide (o.1.length = k) && ((combos o.1).tail.all (vs.contains ·)) &&
    Mark.trapped vs as o.2 o.1 && o.2.all (inBound k o.1)

/-- Der Vertreter einer geprüften Bahn ist eine gute Basis. -/
theorem orbitBound_good {k : ℕ} {vs bs : List ℕ} {as : Mark.LineTable}
    {ts : List Mark.Lines} (h : orbitBound k vs as (bs,ts) = true) :
    GoodBasis k vs bs := by
  simp only [orbitBound, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlen,hall⟩,_⟩,_⟩ := h
  have hmem : ∀ a ∈ (combos bs).tail, a ∈ vs := by
    intro a ha
    have ha' := List.all_eq_true.mp hall a ha
    exact List.contains_iff_mem.mp ha'
  exact ⟨hlen,hmem⟩

/-- Die Maskenmengen einer geprüften Bahn sind abgeschlossen. -/
theorem orbitBound_trapped {k : ℕ} {vs bs : List ℕ} {as : Mark.LineTable}
    {ts : List Mark.Lines} (h : orbitBound k vs as (bs,ts) = true) :
    Mark.trapped vs as ts bs = true := by
  simp only [orbitBound, Bool.and_eq_true] at h
  exact h.1.2

/-- Alle Maskenmengen einer geprüften Bahn erfüllen die Schlüsselschranke. -/
theorem orbitBound_inBound {k : ℕ} {vs bs : List ℕ} {as : Mark.LineTable}
    {ts : List Mark.Lines} (h : orbitBound k vs as (bs,ts) = true) :
    ts.all (inBound k bs) = true := by
  simp only [orbitBound, Bool.and_eq_true] at h
  exact h.2

/-- Eine geprüfte Bahn enthält keine gute Basis mit größerem Schlüssel. -/
theorem orbitBound_avoids {k : ℕ} {vs bs ds : List ℕ} {as : Mark.LineTable}
    {ts : List Mark.Lines} (h : orbitBound k vs as (bs,ts) = true)
    (hd : GoodBasis k vs ds) (hle : rankKey bs < rankKey ds) :
    Mark.avoids ts ds = true :=
  avoids_of_rank (orbitBound_inBound h) hd hle

end Gruppen2048.PC
