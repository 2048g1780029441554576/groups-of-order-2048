module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Exponent

/-!
# Isomorphismen aus der Quadratabbildung

Für zwei zentrale Erweiterungen betrachten wir das Faserprodukt über den
gegebenen Isomorphismus der Quotienten. Die Verträglichkeit der Quadrate
besagt genau, dass jedes Quadrat im Graphen des Isomorphismus der Kerne
liegt. Im Quotienten nach diesem Graphen kann man linear einen Faktor
abspalten. Der verbleibende Unterraum hat im Faserprodukt ein Urbild, das
sich auf beide Ausgangsgruppen isomorph projiziert.
-/

@[expose] public section

namespace Gruppen2048

open QuotientGroup (mk')

private abbrev binaryCommGroup {E : Type} [Group E] (h : ∀ x : E, x ^ 2 = 1) :
    CommGroup E where
  mul_comm x y :=
    (Commute.of_orderOf_dvd_two (fun g : E => orderOf_dvd_iff_pow_eq_one.mpr (h g)) x y).eq

/-- Jeder injektive Homomorphismus zwischen zwei elementarabelschen
2-Gruppen hat eine homomorphe Linksinverse. -/
private theorem binary_retraction {A E : Type} [Group A] [Group E]
    (ha : ∀ x : A, x ^ 2 = 1) (he : ∀ y : E, y ^ 2 = 1)
    (j : A →* E) (hj : Function.Injective j) :
    ∃ r : E →* A, ∀ x, r (j x) = x := by
  let : CommGroup A := binaryCommGroup ha
  let : CommGroup E := binaryCommGroup he
  let : Module (ZMod 2) (Additive A) :=
    AddCommGroup.zmodModule (fun x => Additive.toMul.injective (ha x.toMul))
  let : Module (ZMod 2) (Additive E) :=
    AddCommGroup.zmodModule (fun y => Additive.toMul.injective (he y.toMul))
  let f := (MonoidHom.toAdditive j).toZModLinearMap 2
  have hf : Function.Injective f := fun _ _ h => hj h
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨MonoidHom.toAdditive.symm g.toAddMonoidHom,
    fun x => LinearMap.congr_fun hg (Additive.ofMul x)⟩

/-- Ist eine Projektion surjektiv und wirkt r auf ihrem Kern als
Bijektion, so ist ihre Einschränkung auf den Kern von r ein Isomorphismus. -/
private theorem kernel_projection {P X A : Type} [Group P] [Group X] [Group A]
    (p : P →* X) (r : P →* A) (s : A →* P) (hp : Function.Surjective p)
    (hs : ∀ z, p (s z) = 1) (hk : ∀ x, p x = 1 → ∃ z, s z = x)
    (hr : ∀ z, r (s z) = z) : Nonempty (r.ker ≃* X) := by
  let f := p.comp r.ker.subtype
  refine ⟨MulEquiv.ofBijective f ⟨(injective_iff_map_eq_one f).mpr ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨z, hz⟩ := hk x.val hx
    have hz' : z = 1 := (hr z).symm.trans ((congrArg r hz).trans x.property)
    apply Subtype.ext
    exact hz.symm.trans ((congrArg s hz').trans (map_one s))
  · intro y
    obtain ⟨x, hx⟩ := hp y
    have hrx : x / s (r x) ∈ r.ker := by
      rw [MonoidHom.mem_ker, map_div, hr, div_self']
    refine ⟨⟨x / s (r x), hrx⟩, ?_⟩
    change p (x / s (r x)) = y
    rw [map_div, hs, div_one, hx]

variable {G H : Type} [Group G] [Group H]
variable {K : Subgroup G} {L : Subgroup H} [K.Normal] [L.Normal]

private def fiber (b : (G ⧸ K) ≃* (H ⧸ L)) : Subgroup (G × H) :=
  (b.toMonoidHom.comp ((mk' K).comp (MonoidHom.fst G H))).eqLocus
    ((mk' L).comp (MonoidHom.snd G H))

private theorem fiber_mem (b : (G ⧸ K) ≃* (H ⧸ L)) (x : K) (y : L) :
    ((x : G), (y : H)) ∈ fiber b := by
  change b (mk' K x) = mk' L y
  have hx : mk' K x = 1 := (QuotientGroup.eq_one_iff _).mpr x.property
  have hy : mk' L y = 1 := (QuotientGroup.eq_one_iff _).mpr y.property
  rw [hx, hy, map_one]

private def fiberRight (b : (G ⧸ K) ≃* (H ⧸ L)) : L →* fiber b :=
  ((1 : L →* G).prod L.subtype).codRestrict (fiber b) (fun y => fiber_mem b 1 y)

private def fiberLeft (b : (G ⧸ K) ≃* (H ⧸ L)) : K →* fiber b :=
  (K.subtype.prod (1 : K →* H)).codRestrict (fiber b) (fun x => fiber_mem b x 1)

private def diagonal (a : K ≃* L) (b : (G ⧸ K) ≃* (H ⧸ L)) : K →* fiber b :=
  (K.subtype.prod (L.subtype.comp a.toMonoidHom)).codRestrict (fiber b)
    (fun x => fiber_mem b x (a x))

private theorem diagonal_normal (hK : K ≤ Subgroup.center G) (hL : L ≤ Subgroup.center H)
    (a : K ≃* L) (b : (G ⧸ K) ≃* (H ⧸ L)) : (diagonal a b).range.Normal := by
  apply Subgroup.normal_of_le_center
  rintro _ ⟨x, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro p
  exact Subtype.ext (Prod.ext (Subgroup.mem_center_iff.mp (hK x.property) p.val.1)
    (Subgroup.mem_center_iff.mp (hL (a x).property) p.val.2))

private theorem diagonal_inj (a : K ≃* L) (b : (G ⧸ K) ≃* (H ⧸ L))
    [(diagonal a b).range.Normal] :
    Function.Injective ((mk' (diagonal a b).range).comp (fiberRight b)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro y hy
  have hm : fiberRight b y ∈ (diagonal a b).range :=
    (QuotientGroup.eq_one_iff _).mp hy
  obtain ⟨x, hx⟩ := hm
  have hx1 : x = 1 := Subtype.ext (congrArg (fun p : fiber b => p.val.1) hx)
  have he : a x = y := Subtype.ext (congrArg (fun p : fiber b => p.val.2) hx)
  rw [← he, hx1, map_one]

private theorem fiber_projects_left (b : (G ⧸ K) ≃* (H ⧸ L)) (r : fiber b →* L)
    (hr : ∀ y, r (fiberRight b y) = y) : Nonempty (r.ker ≃* G) := by
  let p := (MonoidHom.fst G H).comp (fiber b).subtype
  refine kernel_projection p r (fiberRight b) ?_ (fun _ => rfl) ?_ hr
  · intro x
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective L (b (mk' K x))
    exact ⟨⟨(x, y), hy.symm⟩, rfl⟩
  · intro z hz
    change z.val.1 = 1 at hz
    have h : b (mk' K z.val.1) = mk' L z.val.2 := z.property
    rw [hz, map_one, map_one] at h
    exact ⟨⟨z.val.2, (QuotientGroup.eq_one_iff _).mp h.symm⟩, Subtype.ext (Prod.ext hz.symm rfl)⟩

private theorem fiber_projects_right (a : K ≃* L) (b : (G ⧸ K) ≃* (H ⧸ L)) (r : fiber b →* L)
    (hr : ∀ x, r (fiberLeft b x) = a x) : Nonempty (r.ker ≃* H) := by
  let p := (MonoidHom.snd G H).comp (fiber b).subtype
  refine kernel_projection p r ((fiberLeft b).comp a.symm.toMonoidHom) ?_ (fun _ => rfl) ?_ ?_
  · intro y
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective K (b.symm (mk' L y))
    have h : b (mk' K x) = mk' L y := by rw [hx, b.apply_symm_apply]
    exact ⟨⟨(x, y), h⟩, rfl⟩
  · intro z hz
    change z.val.2 = 1 at hz
    have h : b (mk' K z.val.1) = mk' L z.val.2 := z.property
    rw [hz, map_one, b.map_eq_one_iff] at h
    let x : K := ⟨z.val.1, (QuotientGroup.eq_one_iff _).mp h⟩
    refine ⟨a x, ?_⟩
    change fiberLeft b (a.symm (a x)) = z
    rw [a.symm_apply_apply]
    exact Subtype.ext (Prod.ext rfl hz.symm)
  · intro y
    exact (hr (a.symm y)).trans (a.apply_symm_apply y)

/-- Sind die Kerne zentrale Gruppen vom Exponenten höchstens zwei und sind
die Quadrate mit den Isomorphismen der Kerne und Quotienten verträglich,
so sind die Ausgangsgruppen isomorph. -/
theorem square_iso (hK : K ≤ Subgroup.center G) (hL : L ≤ Subgroup.center H)
    (k2 : ∀ x : K, x ^ 2 = 1) (l2 : ∀ y : L, y ^ 2 = 1)
    (a : K ≃* L) (b : (G ⧸ K) ≃* (H ⧸ L))
    (sqG : ∀ x : G, x ^ 2 ∈ K) (sqH : ∀ y : H, y ^ 2 ∈ L)
    (h : ∀ x : G, ∀ y : H, b (x : G ⧸ K) = (y : H ⧸ L) →
      a ⟨x ^ 2, sqG x⟩ = ⟨y ^ 2, sqH y⟩) : Nonempty (G ≃* H) := by
  let D := (diagonal a b).range
  let : D.Normal := diagonal_normal hK hL a b
  have he : ∀ q : (fiber b) ⧸ D, q ^ 2 = 1 := by
    intro q
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective D q
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨⟨z.val.1 ^ 2, sqG _⟩, Subtype.ext (Prod.ext rfl ?_)⟩
    exact congrArg Subtype.val (h z.val.1 z.val.2 z.property)
  obtain ⟨u, hu⟩ := binary_retraction l2 he ((mk' D).comp (fiberRight b)) (diagonal_inj a b)
  let r := u.comp (mk' D)
  have hr (y : L) : r (fiberRight b y) = y := hu y
  have hl (x : K) : r (fiberLeft b x) = a x := by
    have hd : fiberLeft b x * fiberRight b (a x) ∈ D := by
      refine ⟨x, Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact (mul_one (x : G)).symm
      · exact (one_mul (a x : H)).symm
    have h1 : r (fiberLeft b x * fiberRight b (a x)) = 1 :=
      (congrArg u ((QuotientGroup.eq_one_iff _).mpr hd)).trans (map_one u)
    rw [map_mul, hr] at h1
    apply mul_right_cancel (b := a x)
    rw [h1, ← sq, ← map_pow, k2, map_one]
  obtain ⟨e⟩ := fiber_projects_left b r hr
  obtain ⟨f⟩ := fiber_projects_right a b r hl
  exact ⟨e.symm.trans f⟩

end Gruppen2048
