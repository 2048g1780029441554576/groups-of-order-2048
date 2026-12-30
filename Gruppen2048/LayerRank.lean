module

public import Gruppen2048.LayerCell

/-! Fixpunktzahl in einer Klasse der oberen Translationen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

theorem affine_image_card {W Y : Type} [AddCommGroup W] [Module F W] [Module.Finite F W]
    (N : Submodule F W) (D : W →ₗ[F] W) (h : N ≤ N.comap D) (b : W)
    (f : W → Y) (fix : Y → Prop) (he : ∀ x y, f x = f y ↔ x-y ∈ N)
    (hf : ∀ x, fix (f x) ↔ b+D x ∈ N) [Decidable (b ∈ N ⊔ LinearMap.range D)] :
    Nat.card {y // y ∈ Set.range f ∧ fix y} =
      if b ∈ N ⊔ LinearMap.range D then
        2 ^ (Module.finrank F W - Module.finrank F ↥(N ⊔ LinearMap.range D)) else 0 := by
  rw [← affine_card N D h]
  obtain ⟨g,hg⟩ := N.mkQ_surjective.hasRightInverse
  have eq (x y) : f x = f y ↔ N.mkQ x = N.mkQ y := by
    rw [he,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  let e : {x : W ⧸ N // FixedAffine N D h b x} → {y // y ∈ Set.range f ∧ fix y} :=
    fun x => ⟨f (g x.val),⟨_,rfl⟩,(hf _).mpr ((fixedAffine_mk N D h b _).mp
      (by rw [hg _]; exact x.property))⟩
  apply Eq.symm
  apply Nat.card_congr
  refine Equiv.ofBijective e ⟨fun x y heq => Subtype.ext ?_,?_⟩
  · have hh := (eq (g x.val) (g y.val)).mp (congrArg Subtype.val heq)
    rwa [hg _,hg _] at hh
  · rintro ⟨_,⟨x,rfl⟩,hx⟩
    refine ⟨⟨N.mkQ x,(fixedAffine_mk N D h b x).mpr ((hf x).mp hx)⟩,Subtype.ext ?_⟩
    exact (eq (g (N.mkQ x)) x).mpr (hg _)

namespace Start

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r)
    (x : Lower r) (P : Sym r) {U : V k ≃* V k}
    (ht : OnTop (⟨A,r⟩ : Frame d e h k) P.val U)

noncomputable def pointsFixed :=
  Nat.card {y : Points r // y ∈ o.cell x ∧ P • y = y}

include ht in
theorem fixed_rank (b : Pair d → Vec k) (hb : P • o.classOf (x,0) = o.classOf (x,b))
    [Decidable (b ∈ o.periods x ⊔ LinearMap.range (deltaTop P.val U))] :
    o.pointsFixed x P =
      if b ∈ o.periods x ⊔ LinearMap.range (deltaTop P.val U) then
        2 ^ (Module.finrank F (Pair d → Vec k) -
          Module.finrank F ↥(o.periods x ⊔ LinearMap.range (deltaTop P.val U))) else 0 :=
  affine_image_card _ _ (o.stable x P ht b hb) b (fun p => o.classOf (x,p))
    (fun z => P • z = z) (o.class_eq x) (o.fixed_test x P ht b hb)

include ht in
theorem fixed_zero (hb : P • o.classOf (x,0) ∉ o.cell x) : o.pointsFixed x P = 0 := by
  have : IsEmpty {y : Points r // y ∈ o.cell x ∧ P • y = y} := by
    constructor
    rintro ⟨_,⟨p,rfl⟩,hp⟩
    have hh := o.affine P ht hp (-p)
    rw [add_neg_cancel] at hh
    exact hb ⟨_,hh.symm⟩
  exact Nat.card_of_isEmpty

#print axioms fixed_rank
#print axioms fixed_zero

end Start
end Gruppen2048.Binary.Fourth.Layer
