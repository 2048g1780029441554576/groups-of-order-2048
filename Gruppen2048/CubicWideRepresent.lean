module

public import Gruppen2048.CubicWideSamples

/-! Read a bilinear map from the upper triangular coefficients
and check a proposed pair of factorizations on unit vectors. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Diagonal

open Pairing Layers

variable {d m r : ℕ} {ps : Places} {rs : List ℕ}
  {s : Family d 2} {L : Vec d →ₗ[F] Vec r} {p : Factors r}

theorem onUnits (f g : Vec d → Vec 2) (hf : ∀ x y, f (x+y) = f x + f y)
    (hg : ∀ x y, g (x+y) = g x + g y) (hu : ∀ i, f (unit i) = g (unit i)) (x : Vec d) :
    f x = g x := by
  obtain ⟨A,hA⟩ := linear_of_additive f hf
  obtain ⟨B,hB⟩ := linear_of_additive g hg
  have he : A = B := by
    apply lift_hom_ext
    intro i
    rw [← Interval.unit_single_id,hA,hB,hu]
  rw [← hA,← hB,he]

abbrev Rows (m : ℕ) (ps : Places) (rs : List ℕ) (L : Vec d →ₗ[F] Vec r) (p : Factors r) :=
  (∀ (i j : Fin d), j < i → same (p.form (L (unit i)) (L (unit j))) 0) ∧
  ∀ (i j : Fin d) (k : Fin 2) (l : Fin m), ps[l.val]! = (i.val,j.val) →
    p.form (L (unit i)) (L (unit j)) k = unpack m rs[k.val]! l

theorem represents (hp : GoodPlaces d m ps) (hr : SolveRows hp s rs) (ht : Rows m ps rs L p) :
    Represents s L p := by
  intro x y
  refine onUnits (fun v => cross s v y) (fun v => p.form (L v) (L y))
    (fun _ _ => cross_split_left _ _ _ _) ?_ ?_ x
  · intro a b
    funext k
    simp only [Factors.form,map_add,Pi.add_apply,add_mul]
  intro i
  refine onUnits (cross s (unit i)) (fun v => p.form (L (unit i)) (L v))
    (cross_split_right _ _) ?_ ?_ y
  · intro a b
    funext k
    simp only [Factors.form,map_add,Pi.add_apply,mul_add]
  intro j
  have hz (q : Pair d) (h : q.val ≠ (i,j)) :
      (unit i q.val.1 * unit j q.val.2) • coeff s q = 0 := by
    by_cases hi : i = q.val.1
    · have hj : j ≠ q.val.2 := fun he => h (Prod.ext hi.symm he.symm)
      simp [unit,hj]
    · simp [unit,hi]
  rcases le_or_gt i j with hij | hij
  · let q : Pair d := ⟨(i,j),hij⟩
    rw [cross,Fintype.sum_eq_single q (fun w hw => hz w (fun he => hw (Subtype.ext he)))]
    have he : unit i q.val.1 * unit j q.val.2 = 1 := by simp [q,unit]
    rw [he,one_smul]
    obtain ⟨l,hl⟩ := (placesEquiv hp).surjective q
    funext k
    change s.val k q = _
    rw [← hl,← hr.2]
    exact (ht.2 i j k l (by rw [places_get hp l,hl])).symm
  · rw [funext (ht.1 i j hij)]
    exact Finset.sum_eq_zero fun q _ => hz q (fun he => hij.not_ge (by have hh : q.val.1 ≤ q.val.2 := q.property; rw [he] at hh; exact hh))

#print axioms represents

end Gruppen2048.Binary.Third.Wide.Diagonal
