module

public import Gruppen2048.FactorModel
public import Gruppen2048.PcLastLayer
public import Gruppen2048.Coordinates

/-! Central extensions over an identified quotient. The kernel and quotient
isomorphisms in the cochain test are induced by the same isomorphism. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open FactorModel

variable {G H H' A A' : Type} [Group G] [Group H] [Group H'] [CommGroup A] [CommGroup A']

theorem extension_exists (N : Subgroup G) [N.Normal] (hc : N ≤ Subgroup.center G)
    (a : A ≃* N) (b : H ≃* (G ⧸ N)) :
    ∃ (f : H → H → A) (hf : IsNormalizedCocycle f), Nonempty (Model hf ≃* G) := by
  classical
  let π := QuotientGroup.mk' N
  let i := N.subtype.comp a.toMonoidHom
  have hi : Function.Injective i := fun _ _ he => a.injective (Subtype.ext he)
  have hc' (x : G) (v : A) : x * i v = i v * x :=
    Subgroup.mem_center_iff.mp (hc (a v).property) x
  have hex (g : G) (hg : π g = 1) : ∃ v, i v = g := by
    let u : N := ⟨g,(QuotientGroup.eq_one_iff _).mp hg⟩
    exact ⟨a.symm u,congrArg Subtype.val (a.apply_symm_apply u)⟩
  let r (x : H) := if x = 1 then 1 else representative N (b x)
  have hr (x : H) : π (r x) = b x := by
    by_cases h : x = 1
    · simp [r,h]
    · simpa only [r,ite_eq_right h] using mk_representative N (b x)
  have hr1 : r 1 = 1 := ite_eq_left rfl
  have hxy (x y : H) : ∃ v, i v * r (x*y) = r x * r y := by
    obtain ⟨v,hv⟩ := hex (r x * r y / r (x*y)) (by rw [map_div,map_mul,hr,hr,hr,map_mul,div_self'])
    exact ⟨v,by rw [hv,div_mul_cancel]⟩
  choose f hf using hxy
  have hnorm : IsNormalizedCocycle f := by
    refine ⟨fun x => hi ?_,fun x => hi ?_,fun x y z => hi ?_⟩
    · have h := hf 1 x
      rw [hr1,one_mul,one_mul] at h
      rw [map_one]
      exact mul_right_cancel (h.trans (one_mul _).symm)
    · have h := hf x 1
      rw [hr1,mul_one,mul_one] at h
      rw [map_one]
      exact mul_right_cancel (h.trans (one_mul _).symm)
    · apply mul_right_cancel (b := r (x*y*z))
      rw [map_mul,map_mul,mul_assoc,hf,← mul_assoc,hf,mul_assoc,mul_assoc x,
        mul_assoc (i (f y z)),hf,← mul_assoc (i (f y z)),← hc' (r x),mul_assoc (r x) (i (f y z)),hf]
  let g : Model hnorm →* G := {
    toFun x := i x.k * r x.q
    map_one' := by rw [one_k,one_q,map_one,hr1,one_mul]
    map_mul' x y := by
      change i (x.k * y.k * f x.q y.q) * r (x.q*y.q) = i x.k * r x.q * (i y.k * r y.q)
      rw [map_mul,map_mul,mul_assoc,hf,mul_assoc,mul_assoc,← mul_assoc (r x.q),hc',mul_assoc] }
  have hπ (x : Model hnorm) : π (g x) = b x.q := by
    change π (i x.k * r x.q) = _
    rw [map_mul,show π (i x.k) = 1 from (QuotientGroup.eq_one_iff _).mpr (a x.k).property,
      one_mul,hr]
  have hinj : Function.Injective g := by
    intro x y he
    have hq := b.injective ((hπ x).symm.trans ((congrArg π he).trans (hπ y)))
    change i x.k * r x.q = i y.k * r y.q at he
    rw [hq] at he
    exact Model.ext (hi (mul_right_cancel he)) hq
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := b.surjective (π y)
    obtain ⟨v,hv⟩ := hex (y / r x) (by rw [map_div,hr,hx,div_self'])
    exact ⟨⟨v,x⟩,show i v * r x = y by rw [hv,div_mul_cancel]⟩
  exact ⟨f,hnorm,⟨MulEquiv.ofBijective g ⟨hinj,hsurj⟩⟩⟩

variable {f : H → H → A} {f' : H' → H' → A'}
    {hf : IsNormalizedCocycle f} {hf' : IsNormalizedCocycle f'}

theorem induced_of_map (e : Model hf ≃* Model hf')
    (he : (projection hf).ker.map e.toMonoidHom = (projection hf').ker) :
    ∃ (a : A ≃* A') (b : H ≃* H'), Induces a b e := by
  let a := (kernelEquiv hf).trans (((e.subgroupMap _).trans
    (MulEquiv.subgroupCongr he)).trans (kernelEquiv hf').symm)
  let b := (quotientEquiv hf).symm.trans
    ((QuotientGroup.congr _ _ e he).trans (quotientEquiv hf'))
  refine ⟨a,b,⟨fun k => ?_,fun x => ?_⟩⟩
  · have hm := Subgroup.mem_map_of_mem e.toMonoidHom (inclusion_mem_ker hf k)
    rw [he] at hm
    exact Model.ext rfl (MonoidHom.mem_ker.mp hm)
  · change projection hf' (e x) = b (quotientEquiv hf (QuotientGroup.mk' _ x))
    unfold b
    rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    rfl

theorem extension_iso_iff_cochain {i : ℕ}
    (hk : (projection hf).ker = series (Model hf) i)
    (hk' : (projection hf').ker = series (Model hf') i) :
    Nonempty (Model hf ≃* Model hf') ↔
      ∃ (a : A ≃* A') (b : H ≃* H') (w : H → A'),
        ∀ x y, a (f x y) * w (x*y) = w x * w y * f' (b x) (b y) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨a,b,he⟩ := induced_of_map e (by rw [hk,hk',series_iso])
    exact ⟨a,b,_,cochainOfIso_spec he⟩
  · rintro ⟨a,b,w,hw⟩
    exact ⟨isoOfCochain hf hf' a b w hw⟩

end Gruppen2048.Binary.Fourth
