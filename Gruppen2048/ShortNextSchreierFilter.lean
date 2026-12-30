module
public import Gruppen2048.ShortNextSchreierMoves

/-! Vom C++-Filter bleibt je Kante nur ein positives Wort und ein Bit.
Die Liste wird von hinten abgearbeitet, damit der bereits geprüfte Rest
genau die bisherigen Erzeuger enthält. Keine Inversenberechnung im Prüfer. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextSchreier
open State Descent
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {Γ C : Type} [Group Γ]

theorem replace {x z g : Γ} {xs ds : List Γ} (h : cl xs = cl ds)
    (hg : g ∈ cl ds) (he : x = g*z) : cl (x::xs) = cl (z::ds) := by
  refine le_antisymm (cl_le ?_ (h.le.trans (cl_mono z ds))) (cl_le ?_ (h.ge.trans (cl_mono x xs)))
  · rw [he]
    exact mul_mem (cl_mono z ds hg) (head_mem z ds)
  · have hm := (cl (x::xs)).mul_mem (inv_mem (cl_mono x xs (h.ge hg))) (head_mem x xs)
    rwa [show g⁻¹*x = z by rw [he,inv_mul_cancel_left]] at hm

def times (e : C) (mul : C → C → C) (ds : List C) (z : C) : List ℕ → C
  | [] => z
  | i::is => mul (ds.getD i e) (times e mul ds z is)

abbrev Hint := Bool × List ℕ

def check [BEq C] (e : C) (mul : C → C → C) : List C → List C → List Hint → Bool
  | [], [], [] => true
  | x::xs, ds, (false,w)::ws => x == times e mul ds e w && check e mul xs ds ws
  | x::xs, z::ds, (true,w)::ws => x == times e mul ds z w && check e mul xs ds ws
  | _,_,_ => false

variable {e : C} {mul : C → C → C} {code : Γ → C}

structure Coding (code : Γ → C) (e : C) (mul : C → C → C) : Prop where
  inj : Function.Injective code
  one : code 1 = e
  prod : ∀ a b, code (a*b) = mul (code a) (code b)

theorem Coding.word (h : Coding code e mul) (ds : List Γ) (z : Γ) (w : List ℕ) :
    ∃ g ∈ cl ds, times e mul (ds.map code) (code z) w = code (g*z) := by
  induction w with
  | nil => exact ⟨1,one_mem _,by rw [times,one_mul]⟩
  | cons i w ih =>
    obtain ⟨g,hg,he⟩ := ih
    have entry : ∃ t ∈ cl ds, (ds.map code).getD i e = code t := by
      by_cases hi : i < ds.length
      · refine ⟨ds[i],Subgroup.subset_closure (List.getElem_mem hi),?_⟩
        simp [List.getD_eq_getElem?_getD,hi]
      · refine ⟨1,one_mem _,?_⟩
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),h.one]
    obtain ⟨t,ht,et⟩ := entry
    exact ⟨t*g,mul_mem ht hg,by rw [times,et,he,mul_assoc,← h.prod]⟩

theorem Coding.sound [BEq C] [LawfulBEq C] (h : Coding code e mul) (xs ds : List Γ)
    (ws : List Hint) (ok : check e mul (xs.map code) (ds.map code) ws = true) :
    cl xs = cl ds := by
  induction ws generalizing xs ds with
  | nil =>
    cases xs <;> cases ds <;> simp only [List.map_nil,List.map_cons,check] at ok <;>
      first | rfl | contradiction
  | cons w ws ih =>
    obtain ⟨b,w⟩ := w
    cases xs with
    | nil => cases ds <;> cases b <;> simp [check] at ok
    | cons x xs =>
      cases b with
      | false =>
        simp only [List.map_cons,check,Bool.and_eq_true,beq_iff_eq] at ok
        obtain ⟨g,hg,he⟩ := h.word ds 1 w
        rw [h.one,mul_one] at he
        have hx := h.inj (ok.1.trans he)
        have eq := ih xs ds ok.2
        exact le_antisymm (cl_le (hx.symm ▸ hg) eq.le) (eq.ge.trans (cl_mono x xs))
      | true =>
        cases ds with
        | nil => simp [check] at ok
        | cons z ds =>
          simp only [List.map_cons,check,Bool.and_eq_true,beq_iff_eq] at ok
          obtain ⟨g,hg,he⟩ := h.word ds z w
          exact replace (ih xs ds ok.2) hg (h.inj (ok.1.trans he))

#print axioms Coding.sound
end Gruppen2048.Fifth.ShortNextSchreier
