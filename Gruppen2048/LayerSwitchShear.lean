module

public import Gruppen2048.LayerQuotient
public import Gruppen2048.LayerRestMap
public import Gruppen2048.LayerCanonical

/-! Gemeinsame Zählung vor der Wahl von Vertretern für die unteren
Klassen. Der Faktor für den Scherkern wird anschließend durch die
Projektion beseitigt. Die Scherwirkung darf nichttreu sein. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Interval

theorem Switch.fibre_sum {S X : Type} [AddCommGroup S] [Module F S]
    [AddCommGroup X] [Module F X] [Fintype S] [Fintype X]
    (f : S →ₗ[F] X) (hf : Function.Surjective f) (w : X → ℕ) :
    ∑ p, w (f p) = Nat.card (LinearMap.ker f) * ∑ x, w x := by
  classical
  rw [← Fintype.sum_fiberwise f (fun p => w (f p)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨p,rfl⟩ := hf x
  have hc := Nat.card_congr (translateFibre f p)
  rw [hc,Nat.card_eq_fintype_card]
  simp [show ∀ x : {x // f x = f p}, f x.val = f p from fun x => x.property]

theorem Switch.card_domain {S X : Type} [AddCommGroup S] [Module F S]
    [AddCommGroup X] [Module F X] [Finite S] (f : S →ₗ[F] X) :
    Nat.card S = Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) := by
  classical
  let := Fintype.ofFinite S
  let : Finite (LinearMap.range f) := Finite.of_surjective _ f.surjective_rangeRestrict
  let := Fintype.ofFinite (LinearMap.range f)
  have he := Switch.fibre_sum f.rangeRestrict f.surjective_rangeRestrict (fun _ => 1)
  simpa only [LinearMap.ker_rangeRestrict,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_one,Nat.card_eq_fintype_card] using he

namespace Start

attribute [local instance] lowerGroup restGroup

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r) (P : Sym r)

theorem fixed_raw [Fintype (Lower r)] :
    Nat.card (Params d e h k) * Nat.card (MulAction.fixedBy (Points r) P) =
      Nat.card (Rest r) * ∑ x : Lower r, o.pointsFixed x P := by
  classical
  let N := LinearMap.range (lowerMap r)
  let : Finite (LowerQuot r) := Finite.of_surjective _ N.mkQ_surjective
  let := Fintype.ofFinite (LowerQuot r)
  obtain ⟨v,hv⟩ := N.mkQ_surjective.hasRightInverse
  have he (x : Lower r) : o.pointsFixed x P = o.pointsFixed (v (N.mkQ x)) P := by
    have hc : o.cell x = o.cell (v (N.mkQ x)) :=
      congrArg Subtype.val ((o.index_iff _ _).mpr (hv _).symm)
    unfold pointsFixed
    rw [hc]
  have hk : LinearMap.ker (lowerMap r) = LinearMap.ker (shearMatrix r) := by
    ext p
    rw [LinearMap.mem_ker,LinearMap.mem_ker,Subtype.ext_iff]
    rfl
  have : Finite (Params d e h k) := Module.finite_of_finite F
  have hc := Switch.card_domain (lowerMap r)
  rw [hk] at hc
  rw [hc,o.fixed_quotient P v hv,mul_assoc]
  apply congrArg (Nat.card (Rest r) * ·)
  have hs := Switch.fibre_sum N.mkQ N.mkQ_surjective (fun i => o.pointsFixed (v i) P)
  rw [Submodule.ker_mkQ] at hs
  exact hs.symm.trans (Finset.sum_congr rfl fun x _ => (he x).symm)

variable {Y : Type} [AddCommGroup Y] [Module F Y] [Module.Finite F Y]
    {U : V k ≃* V k} (ht : OnTop (⟨A,r⟩ : Frame d e h k) P.val U)
    (π : (Pair d → Vec k) →ₗ[F] Y) (hp : Function.Surjective π)
    (hk : LinearMap.ker π = J A.s 1 r.T r.C ⊔ LinearMap.range (deltaTop P.val U))
    (hj : J A.s 1 r.T r.C ≤ LinearMap.ker π)

def goodPair (x y : Lower r) (b : Params d e h k → Pair d → Vec k)
    (p : Params d e h k) : Prop :=
  lowerMap r p = y - x ∧ π (b p) = 0

include ht hp hk in
theorem count_shears (x y : Lower r) (b : Params d e h k → Pair d → Vec k)
    (hy : P • o.classOf (x,0) ∈ o.cell y)
    (hb : ∀ p, lowerMap r p = y - x → P • o.classOf (x,0) = o.classOf (x,b p))
    (hd : ∀ p, lowerMap r p = y - x → ∀ u : Rest r,
      π (b (p + u.val)) = π (b p) - o.restMap x π hj u) :
    Nat.card (Rest r) * o.pointsFixed x P =
      2 ^ Module.finrank F Y * Nat.card {p // goodPair π x y b p} := by
  classical
  by_cases hm : y - x ∈ LinearMap.range (lowerMap r)
  · obtain ⟨p,hp'⟩ := hm
    have : Finite (Params d e h k) := Module.finite_of_finite F
    have : Module.Finite F (Rest r) := Module.Finite.of_finite
    rw [o.fixed_rank x P ht (b p) (hb p hp'), projected_count _ _ _ π (o.restMap x π hj) hp hk
      (o.J_le_periods _) (o.rest_image x π hj),card_eq_two_pow_finrank,swap_power]
    apply congrArg (2 ^ Module.finrank F Y * ·)
    let add (u : Rest r) := p + u.val
    have lower (u : Rest r) : lowerMap r (add u) = y - x := by
      have hz : lowerMap r u.val = 0 := Subtype.ext (LinearMap.mem_ker.mp u.property)
      rw [show add u = p + u.val from rfl, map_add,hp',hz,add_zero]
    have upper (u : Rest r) : goodPair π x y b (add u) ↔ o.restMap x π hj u = π (b p) := by
      rw [goodPair,and_iff_right (lower u),show add u = p + u.val from rfl,
        hd p hp' u,sub_eq_zero,eq_comm]
    let f : {u : Rest r // o.restMap x π hj u = π (b p)} → {q // goodPair π x y b q} :=
      fun u => ⟨add u.val,(upper u.val).mpr u.property⟩
    apply Nat.card_congr
    refine Equiv.ofBijective f ⟨?_,?_⟩
    · intro u v he
      exact Subtype.ext (Subtype.ext (add_left_cancel (show p + u.val.val = p + v.val.val from
        congrArg Subtype.val he)))
    · rintro ⟨q,hq⟩
      have hz : lowerMap r (q-p) = 0 := by rw [map_sub,hq.1,hp',sub_self]
      let u : Rest r := ⟨q-p,LinearMap.mem_ker.mpr (congrArg Subtype.val hz)⟩
      have he : add u = q := add_sub_cancel _ _
      exact ⟨⟨u,(upper u).mp (he.symm ▸ hq)⟩,Subtype.ext he⟩
  · have hn : P • o.classOf (x,0) ∉ o.cell x := by
      rintro ⟨q,hq⟩
      obtain ⟨p,hy'⟩ := hy
      exact hm ((o.cell_iff y x).mp (o.cell_eq (hy'.trans hq.symm)))
    have : IsEmpty {p // goodPair π x y b p} := ⟨fun p => hm ⟨p.val,p.property.1⟩⟩
    rw [o.fixed_zero x P ht hn,mul_zero,Nat.card_of_isEmpty,mul_zero]

include ht hp hk in
theorem fixed_joint [Fintype (Lower r)]
    (y : Lower r → Lower r) (b : Lower r → Params d e h k → Pair d → Vec k)
    (hy : ∀ x, P • o.classOf (x,0) ∈ o.cell (y x))
    (hb : ∀ x p, lowerMap r p = y x - x → P • o.classOf (x,0) = o.classOf (x,b x p))
    (hd : ∀ x p, lowerMap r p = y x - x → ∀ u : Rest r,
      π (b x (p + u.val)) = π (b x p) - o.restMap x π hj u) :
    Nat.card (Params d e h k) * Nat.card (MulAction.fixedBy (Points r) P) =
      2 ^ Module.finrank F Y * Nat.card {v : Lower r × Params d e h k //
        goodPair π v.1 (y v.1) (b v.1) v.2} := by
  have : Finite (Params d e h k) := Module.finite_of_finite F
  let e : (Σ x, {p // goodPair π x (y x) (b x) p}) ≃
      {v : Lower r × Params d e h k // goodPair π v.1 (y v.1) (b v.1) v.2} :=
    { toFun := fun z => ⟨(z.1,z.2.val),z.2.property⟩
      invFun := fun z => ⟨z.val.1,z.val.2,z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [o.fixed_raw P,← Nat.card_congr e,Nat.card_sigma,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ =>
    o.count_shears P ht π hp hk hj x (y x) (b x) (hy x) (hb x) (hd x)

#print axioms fixed_raw
#print axioms count_shears
#print axioms fixed_joint

end Start
end Gruppen2048.Binary.Fourth.Layer
