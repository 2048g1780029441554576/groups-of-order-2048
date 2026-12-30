module

public import Gruppen2048.LayerUnmove
public import Gruppen2048.LayerPartition

/-! Die unteren Klassen sind genau der Quotient des Lösungsraums
durch das Bild der gemeinsamen Schermatrix. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third Third.Interval

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r) (x y : Lower r)

local instance lowerGroup (r : Next A k) : AddCommGroup (Lower r) :=
  @Submodule.addCommGroup F (X d e h k) _ Prod.instAddCommGroup _ (LinearMap.ker (equations r))

theorem cell_iff_move :
    o.cell x = o.cell y ↔ ∃ p : Params d e h k, x = moveLower y p := by
  constructor
  · intro he
    obtain ⟨i,hi,hl⟩ := (o.same_cell x y).mp he
    obtain ⟨a,b,w,hw,hb,hg⟩ := unmove A (g:=o.g+x.val.1) (f:=o.g+y.val.1) i hi
    rw [add_assoc] at hg
    obtain ⟨z,hz⟩ := (o.liftable_matrix x y hw hb (add_left_cancel hg)).mp hl
    exact ⟨(a,b,z),hz⟩
  · rintro ⟨p,rfl⟩
    exact o.move_cell y p

def lowerMap (r : Next A k) : Params d e h k →ₗ[F] Lower r :=
  (shearMatrix r).codRestrict _ (shear_valid r)

abbrev LowerQuot (r : Next A k) := Lower r ⧸ LinearMap.range (lowerMap r)

theorem cell_iff : o.cell x = o.cell y ↔ x-y ∈ LinearMap.range (lowerMap r) := by
  rw [o.cell_iff_move,LinearMap.mem_range]
  refine exists_congr fun p => ?_
  change x = y + lowerMap r p ↔ lowerMap r p = x-y
  rw [eq_sub_iff_add_eq,add_comm,eq_comm]

theorem index_iff : o.indexOf x = o.indexOf y ↔
    (LinearMap.range (lowerMap r)).mkQ x = (LinearMap.range (lowerMap r)).mkQ y := by
  rw [Subtype.ext_iff,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  exact o.cell_iff x y

theorem lower_bijective (v : LowerQuot r → Lower r)
    (hv : ∀ i, (LinearMap.range (lowerMap r)).mkQ (v i) = i) :
    Function.Bijective (fun i => o.indexOf (v i)) := by
  constructor
  · intro i j hh
    simpa only [hv] using (o.index_iff _ _).mp hh
  · rintro ⟨_,x,rfl⟩
    exact ⟨_,(o.index_iff _ x).mpr (hv _)⟩

theorem fixed_quotient (P : Sym r) (v : LowerQuot r → Lower r)
    (hv : ∀ i, (LinearMap.range (lowerMap r)).mkQ (v i) = i) [Fintype (LowerQuot r)] :
    Nat.card (MulAction.fixedBy (Points r) P) = ∑ i, o.pointsFixed (v i) P :=
  o.fixed_sum P v (o.lower_bijective v hv)

theorem card_cells :
    Nat.card o.Cells =
      2 ^ (Module.finrank F (X d e h k) - Module.finrank F (LinearMap.range (equations r)) -
        Module.finrank F (LinearMap.range (shearMatrix r))) := by
  have : Finite (ActionData d e k) := Module.finite_of_finite F
  have : Finite (Vec e →ₗ[F] Vec k) := Module.finite_of_finite F
  have : Module.Finite F (X d e h k) := Module.Finite.of_finite
  have : Module.Finite F (Lower r) := Module.Finite.of_finite
  let : Module.Finite F (LowerQuot r) := Module.Finite.of_surjective _ (LinearMap.range (lowerMap r)).mkQ_surjective
  obtain ⟨v,hv⟩ := (LinearMap.range (lowerMap r)).mkQ_surjective.hasRightInverse
  rw [← Nat.card_congr (Equiv.ofBijective _ (o.lower_bijective v hv)),card_eq_two_pow_finrank]
  have hk : LinearMap.ker (lowerMap r) = LinearMap.ker (shearMatrix r) := by
    ext p
    rw [LinearMap.mem_ker,LinearMap.mem_ker,Subtype.ext_iff]
    rfl
  have hr := @LinearMap.finrank_range_add_finrank_ker F (Params d e h k) _ _ _ Prod.instAddCommGroup _ _ _ _ _ (lowerMap r)
  rw [hk] at hr
  have hs := @LinearMap.finrank_range_add_finrank_ker F (Params d e h k) _ _ _ Prod.instAddCommGroup _ (X d e h k) Prod.instAddCommGroup _ _ (shearMatrix r)
  have he := @LinearMap.finrank_range_add_finrank_ker F (X d e h k) _ _ _ Prod.instAddCommGroup _ _ _ _ _ (equations r)
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (lowerMap r))
  congr 1
  unfold LowerQuot Lower at *
  omega

#print axioms cell_iff
#print axioms fixed_quotient
#print axioms card_cells

end Gruppen2048.Binary.Fourth.Layer.Start
