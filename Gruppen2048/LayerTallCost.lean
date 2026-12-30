module

public import Gruppen2048.LayerBigBook
public import Gruppen2048.LayerOrbRows

/-! Echte Fixpunktzahlen der Vertreter. Die Codes jeder einzelnen Zeile
können in eigenen Koordinaten verifiziert werden. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Tall

open Third Third.Pairing Orb

variable {d e h k n : ℕ} {r : Frame d e h k}

def Hit (r : Frame d e h k) (p : Mat) (v : ℕ) :=
  ∀ g : stab r, Encodes g.val p → Nat.card (MulAction.fixedBy (Fibre r) g) = v

theorem hit {p : Mat} {c : Eval.Code} {v : ℕ} (ht : (Eval.Entry.mk 1 c v).check = true)
    (hx : ∀ g : stab r, Encodes g.val p → ∃ o : Start r.2, o.Explains g c) : Hit r p v := by
  intro g hg
  obtain ⟨o,ho⟩ := hx g hg
  obtain ⟨he,hv⟩ := Bool.and_eq_true_iff.mp ht
  exact (o.explained_fixed g he ho).trans (eq_of_beq hv)

abbrev Item := Mat × ℕ × ℕ

inductive Rated (r : Frame d e h k) : List Item → Prop
  | nil : Rated r []
  | cons {p v w xs} (h : Hit r p v) (t : Rated r xs) : Rated r ((p,w,v)::xs)

def lines (xs : List Item) := xs.map fun x => (x.1,x.2.1)
def numerator (xs : List Item) := (xs.map fun x => x.2.1 * x.2.2).sum
def denom (xs : List Item) := (xs.map fun x => x.2.1).sum
noncomputable def fee (r : Frame d e h k) := mass r / Nat.card (stab r)

open scoped Classical in
noncomputable def counts (r : Frame d e h k) (p : First d) :=
  if hp : p ∈ stab r then Nat.card (MulAction.fixedBy (Fibre r) (⟨p,hp⟩ : stab r)) else 0

theorem counts_invariant (r : Frame d e h k) : Invariant (stab r) (counts r) := by
  intro x y t ht he
  have hh : x ∈ stab r ↔ y ∈ stab r := by
    constructor
    · intro hx
      rw [← show t⁻¹*(x*t) = y by rw [he,inv_mul_cancel_left]]
      exact (stab r).mul_mem ((stab r).inv_mem ht) ((stab r).mul_mem hx ht)
    · intro hy
      rw [← show (t*y)*t⁻¹ = x by rw [← he,mul_inv_cancel_right]]
      exact (stab r).mul_mem ((stab r).mul_mem ht hy) ((stab r).inv_mem ht)
  by_cases hx : x ∈ stab r
  · have hy := hh.mp hx
    rw [counts,counts,dite_eq_left hx,dite_eq_left hy]
    exact (conjugate_count (X := Fibre r) (⟨x,hx⟩ : stab r) ⟨y,hy⟩ ⟨t,ht⟩ (Subtype.ext he)).symm
  · simp [counts,hx,mt hh.mpr hx]

theorem Rated.amount {xs : List Item} (h : Rated r xs)
    (hm : ∀ z ∈ lines xs, mat d z.1 ∈ stab r ∧ Encodes (mat d z.1) z.1) :
    ((lines xs).map (value (counts r))).sum = numerator xs := by
  induction h with
  | nil => rfl
  | @cons p v w xs h t ih =>
    obtain ⟨hp,he⟩ := hm (p,w) (List.mem_cons_self ..)
    have hv : counts r (mat d p) = v := by
      rw [counts,dite_eq_left hp]
      exact h ⟨_,hp⟩ he
    have hh := ih fun z hz => hm z (List.mem_cons_of_mem _ hz)
    change w * counts r (mat d p) + _ = w * v + numerator xs
    rw [hv,← hh]
    rfl

theorem cost {xs : List Item} {ls : List Line} (w : ValidRows (stab r) ls)
    (h : Rated r xs) (hl : ls = lines xs) (hn : numerator xs / denom xs = n) :
    fee r = n := by
  subst ls
  let := Fintype.ofFinite (stab r)
  have he : mass r = numerator xs := by
    rw [← h.amount w.mem,← w.sum _ (counts_invariant r)]
    unfold mass Orb.total
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [counts,x.property]
  have ho : Nat.card (stab r) = denom xs := by
    have ht := w.sum (fun _ => 1) (fun _ _ _ _ _ => rfl)
    simpa [Orb.total,value,lines,denom,Nat.card_eq_fintype_card,Function.comp_def] using ht
  rwa [fee,he,ho]

#print axioms hit
#print axioms cost
end Gruppen2048.Binary.Fourth.Layer.Tall
