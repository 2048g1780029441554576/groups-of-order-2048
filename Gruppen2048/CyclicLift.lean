module

public import Gruppen2048.SquareIso
public import Mathlib.Algebra.Group.Commutator

/-!
# Lifts für zentrale Erweiterungen mit beliebigem zentralem Kern

Wir verallgemeinern `square_iso` auf zentrale Erweiterungen, deren Kern eine
beliebige zentrale Untergruppe und deren Quotient elementarabelsch ist.

Im Faserprodukt über dem Isomorphismus der Quotienten betrachten wir den
Quotienten E nach dem Graphen des Isomorphismus der Kerne. Verträglichkeit der
Kommutatoren macht E abelsch. Verträglichkeit der Quadrate liefert zu jedem
Element von E ein Element der Ordnung höchstens zwei in derselben Nebenklasse
des Kerns. Daher spaltet der Kern von E ab, und der Kern der Retraktion
projiziert sich isomorph auf beide Ausgangsgruppen.
-/

@[expose] public section

namespace Gruppen2048.CyclicLift
open scoped commutatorElement

open QuotientGroup (mk')

/-! ## Lineare Algebra über dem Körper mit zwei Elementen -/

/-- Eine Gruppe mit kommutativer Multiplikation als kommutative Gruppe. -/
private abbrev commGroupOf {E : Type*} [Group E] (h : ∀ x y : E, x * y = y * x) :
    CommGroup E where
  mul_comm := h

private abbrev binaryCommGroup {E : Type*} [Group E] (h : ∀ x : E, x ^ 2 = 1) :
    CommGroup E where
  mul_comm x y :=
    (Commute.of_orderOf_dvd_two (fun g : E => orderOf_dvd_iff_pow_eq_one.mpr (h g)) x y).eq

/-- Jeder injektive Homomorphismus zwischen zwei elementarabelschen
2-Gruppen hat eine homomorphe Linksinverse. -/
theorem binary_retraction {A E : Type*} [Group A] [Group E]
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

/-! ## Die Elemente der Ordnung höchstens zwei -/

/-- Die Untergruppe der Elemente einer abelschen Gruppe, deren Quadrat trivial ist. -/
def twoTorsion (A : Type*) [CommGroup A] : Subgroup A where
  carrier := {x | x ^ 2 = 1}
  one_mem' := by
    change (1 : A) ^ 2 = 1
    exact one_pow 2
  mul_mem' := by
    intro x y hx hy
    change (x * y) ^ 2 = 1
    rw [mul_pow, show x ^ 2 = 1 from hx, show y ^ 2 = 1 from hy, one_mul]
  inv_mem' := by
    intro x hx
    change (x⁻¹) ^ 2 = 1
    rw [inv_pow, show x ^ 2 = 1 from hx, inv_one]

theorem mem_twoTorsion {A : Type*} [CommGroup A] {x : A} :
    x ∈ twoTorsion A ↔ x ^ 2 = 1 := Iff.rfl

theorem twoTorsion_sq {A : Type*} [CommGroup A] (x : twoTorsion A) : x ^ 2 = 1 := by
  apply Subtype.ext
  change (x : A) ^ 2 = 1
  exact x.property

/-! ## Das Retraktionslemma -/

/-- Retraktionslemma für kommutative Gruppen: Enthält jede Nebenklasse des
Bildes von j ein Element mit trivialem Quadrat, so hat j eine homomorphe
Linksinverse. -/
theorem retraction_comm {L E : Type*} [CommGroup L] [CommGroup E]
    (j : L →* E) (hj : Function.Injective j)
    (h : ∀ x : E, ∃ l : L, (x * j l) ^ 2 = 1) :
    ∃ r : E →* L, ∀ l, r (j l) = l := by
  -- Einschränkung von j auf die Elemente mit trivialem Quadrat
  let i : twoTorsion L →* twoTorsion E :=
    (j.comp (twoTorsion L).subtype).codRestrict (twoTorsion E) (fun w => by
      change (j (w : L)) ^ 2 = 1
      rw [← map_pow, show (w : L) ^ 2 = 1 from w.property, map_one])
  have hi : Function.Injective i := by
    intro u v huv
    have h1 : (i u).val = (i v).val := by rw [huv]
    apply Subtype.ext
    apply hj
    exact h1
  obtain ⟨s, hs⟩ := binary_retraction (A := twoTorsion L) (E := twoTorsion E)
    twoTorsion_sq twoTorsion_sq i hi
  choose c hc using h
  let r0 : E → L := fun x => (s ⟨x * j (c x), hc x⟩ : L) * (c x)⁻¹
  -- Der Wert hängt nicht von der Wahl des Korrekturelements ab
  have key : ∀ (x : E) (l : L) (hl : (x * j l) ^ 2 = 1),
      r0 x = (s ⟨x * j l, hl⟩ : L) * l⁻¹ := by
    intro x l hl
    have hw : (l⁻¹ * c x) ^ 2 = 1 := by
      apply hj
      rw [map_pow, map_one, map_mul, map_inv]
      have h1 : (j l)⁻¹ * j (c x) = (x * j l)⁻¹ * (x * j (c x)) := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      rw [h1, mul_pow, inv_pow, hl, hc x, inv_one, one_mul]
    let w : twoTorsion L := ⟨l⁻¹ * c x, hw⟩
    have hv : (⟨x * j (c x), hc x⟩ : twoTorsion E) =
        (⟨x * j l, hl⟩ : twoTorsion E) * i w := by
      apply Subtype.ext
      change x * j (c x) = x * j l * j (l⁻¹ * c x)
      rw [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
    change (s ⟨x * j (c x), hc x⟩ : L) * (c x)⁻¹ = (s ⟨x * j l, hl⟩ : L) * l⁻¹
    rw [hv, map_mul, hs w]
    change (s ⟨x * j l, hl⟩ : L) * (l⁻¹ * c x) * (c x)⁻¹ = _
    rw [mul_assoc, mul_inv_cancel_right]
  have hmul : ∀ x y : E, r0 (x * y) = r0 x * r0 y := by
    intro x y
    have e1 : x * y * j (c x * c y) = (x * j (c x)) * (y * j (c y)) := by
      rw [map_mul, mul_mul_mul_comm]
    have e2 : (x * y * j (c x * c y)) ^ 2 = 1 := by
      rw [e1, mul_pow, hc x, hc y, one_mul]
    have e3 : (⟨x * y * j (c x * c y), e2⟩ : twoTorsion E) =
        (⟨x * j (c x), hc x⟩ : twoTorsion E) * (⟨y * j (c y), hc y⟩ : twoTorsion E) :=
      Subtype.ext e1
    rw [key (x * y) (c x * c y) e2, e3, map_mul]
    change (s ⟨x * j (c x), hc x⟩ : L) * (s ⟨y * j (c y), hc y⟩ : L) * (c x * c y)⁻¹ =
      ((s ⟨x * j (c x), hc x⟩ : L) * (c x)⁻¹) * ((s ⟨y * j (c y), hc y⟩ : L) * (c y)⁻¹)
    rw [mul_inv, mul_mul_mul_comm]
  refine ⟨MonoidHom.mk' r0 hmul, ?_⟩
  intro l
  have e1 : j l * j l⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have e2 : (j l * j l⁻¹) ^ 2 = 1 := by rw [e1, one_pow]
  have e3 : (⟨j l * j l⁻¹, e2⟩ : twoTorsion E) = 1 := Subtype.ext e1
  change r0 (j l) = l
  rw [key (j l) l⁻¹ e2, e3, map_one, inv_inv]
  exact one_mul l

/-- Retraktionslemma in der Fassung für Gruppen, deren Kommutativität nur als
Aussage vorliegt. Die Kommutativität von L folgt aus der Injektivität. -/
theorem retraction {L E : Type*} [Group L] [Group E]
    (hE : ∀ x y : E, x * y = y * x)
    (j : L →* E) (hj : Function.Injective j)
    (h : ∀ x : E, ∃ l : L, (x * j l) ^ 2 = 1) :
    ∃ r : E →* L, ∀ l, r (j l) = l := by
  have hL : ∀ x y : L, x * y = y * x := by
    intro x y
    apply hj
    rw [map_mul, map_mul]
    exact hE (j x) (j y)
  exact @retraction_comm L E (commGroupOf hL) (commGroupOf hE) j hj h

/-! ## Allgemeine Gruppentheorie -/

/-- Enthält ein Normalteiler alle Quadrate, so enthält er alle Kommutatoren. -/
theorem commutator_mem {G : Type*} [Group G] {K : Subgroup G} [hN : K.Normal]
    (h : ∀ x : G, x ^ 2 ∈ K) (x y : G) : ⁅x, y⁆ ∈ K := by
  have e : ⁅x, y⁆ = (x * y) ^ 2 * (y⁻¹ * (x⁻¹) ^ 2 * y⁻¹⁻¹) * (y⁻¹) ^ 2 := by
    change x * y * x⁻¹ * y⁻¹ = _
    simp only [pow_two, inv_inv, mul_assoc, mul_inv_cancel_left]
  rw [e]
  exact K.mul_mem (K.mul_mem (h _) (hN.conj_mem _ (h _) _)) (h _)

/-- Ist p surjektiv mit Kern gleich dem Bild von s und ist die Verkettung von
s und r bijektiv, so ist die Einschränkung von p auf den Kern von r ein
Isomorphismus. -/
theorem kernel_projection {P X A B : Type*} [Group P] [Group X] [Group A] [Group B]
    (p : P →* X) (r : P →* A) (s : B →* P) (hp : Function.Surjective p)
    (hs : ∀ z, p (s z) = 1) (hk : ∀ x, p x = 1 → ∃ z, s z = x)
    (hinj : ∀ z, r (s z) = 1 → z = 1) (hsurj : ∀ c, ∃ z, r (s z) = c) :
    ∃ e : r.ker ≃* X, ∀ t : r.ker, e t = p t.val := by
  let f : r.ker →* X := p.comp r.ker.subtype
  have hf : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_one f).mpr
      intro x hx
      obtain ⟨z, hz⟩ := hk x.val hx
      have hz1 : z = 1 := by
        apply hinj z
        rw [hz]
        exact MonoidHom.mem_ker.mp x.property
      apply Subtype.ext
      change x.val = 1
      rw [← hz, hz1, map_one]
    · intro y
      obtain ⟨x, hx⟩ := hp y
      obtain ⟨z, hz⟩ := hsurj (r x)
      have hm : x / s z ∈ r.ker := by
        rw [MonoidHom.mem_ker, map_div, hz, div_self']
      refine ⟨⟨x / s z, hm⟩, ?_⟩
      change p (x / s z) = y
      rw [map_div, hs, div_one, hx]
  exact ⟨MulEquiv.ofBijective f hf, fun _ => rfl⟩

/-! ## Das Faserprodukt -/

variable {G H : Type*} [Group G] [Group H]
variable {K : Subgroup G} {L : Subgroup H} [K.Normal] [L.Normal]

/-- Die Gruppe der Paare mit zusammenpassenden Bildern in den Quotienten. -/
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

/-- Der Graph des Isomorphismus der Kerne im Faserprodukt. -/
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

/-- Passen die Kommutatoren zusammen, so ist das Faserprodukt modulo dem
Graphen abelsch. -/
private theorem quotient_comm (a : K ≃* L) (b : (G ⧸ K) ≃* (H ⧸ L))
    [(diagonal a b).range.Normal]
    (sqG : ∀ x : G, x ^ 2 ∈ K) (sqH : ∀ y : H, y ^ 2 ∈ L)
    (hcomm : ∀ (x x' : G) (y y' : H), b (mk' K x) = mk' L y → b (mk' K x') = mk' L y' →
      a ⟨⁅x, x'⁆, commutator_mem sqG x x'⟩ = ⟨⁅y, y'⁆, commutator_mem sqH y y'⟩)
    (q q' : (fiber b) ⧸ (diagonal a b).range) : q * q' = q' * q := by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (diagonal a b).range q
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (diagonal a b).range q'
  have hz : b (mk' K z.val.1) = mk' L z.val.2 := z.property
  have hw : b (mk' K w.val.1) = mk' L w.val.2 := w.property
  have hm : z * w * z⁻¹ * w⁻¹ ∈ (diagonal a b).range := by
    refine ⟨⟨⁅z.val.1, w.val.1⁆, commutator_mem sqG _ _⟩, Subtype.ext (Prod.ext rfl ?_)⟩
    exact congrArg Subtype.val (hcomm z.val.1 w.val.1 z.val.2 w.val.2 hz hw)
  have h1 : mk' (diagonal a b).range (z * w * z⁻¹ * w⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hm
  rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)

/-- Passende Quadrate liefern in jeder Nebenklasse des Kerns ein Element mit
trivialem Quadrat. -/
private theorem quotient_sq (a : K ≃* L) (b : (G ⧸ K) ≃* (H ⧸ L))
    [(diagonal a b).range.Normal]
    (sqG : ∀ x : G, x ^ 2 ∈ K) (sqH : ∀ y : H, y ^ 2 ∈ L)
    (hsq : ∀ x : G, ∃ y : H, b (mk' K x) = mk' L y ∧
      a ⟨x ^ 2, sqG x⟩ = ⟨y ^ 2, sqH y⟩)
    (q : (fiber b) ⧸ (diagonal a b).range) :
    ∃ l : L, (q * ((mk' (diagonal a b).range).comp (fiberRight b)) l) ^ 2 = 1 := by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (diagonal a b).range q
  obtain ⟨y0, hy0, hs⟩ := hsq z.val.1
  have hz : b (mk' K z.val.1) = mk' L z.val.2 := z.property
  have hq : mk' L (z.val.2⁻¹ * y0) = 1 := by
    rw [map_mul, map_inv, ← hz, hy0, inv_mul_cancel]
  have hl : z.val.2⁻¹ * y0 ∈ L := (QuotientGroup.eq_one_iff _).mp hq
  let l : L := ⟨z.val.2⁻¹ * y0, hl⟩
  have hm : (z * fiberRight b l) ^ 2 ∈ (diagonal a b).range := by
    refine ⟨⟨z.val.1 ^ 2, sqG z.val.1⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change z.val.1 ^ 2 = (z.val.1 * 1) ^ 2
      rw [mul_one]
    · have h2 : ((a ⟨z.val.1 ^ 2, sqG z.val.1⟩ : L) : H) = y0 ^ 2 :=
        congrArg Subtype.val hs
      change ((a ⟨z.val.1 ^ 2, sqG z.val.1⟩ : L) : H) =
        (z.val.2 * (z.val.2⁻¹ * y0)) ^ 2
      rw [h2, mul_inv_cancel_left]
  have h3 : mk' (diagonal a b).range ((z * fiberRight b l) ^ 2) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hm
  rw [map_pow, map_mul] at h3
  exact ⟨l, h3⟩

private theorem projects_left (b : (G ⧸ K) ≃* (H ⧸ L)) (r : fiber b →* L)
    (hr : ∀ y, r (fiberRight b y) = y) :
    ∃ e : r.ker ≃* G, ∀ t : r.ker, e t = t.val.val.1 := by
  let p : fiber b →* G := (MonoidHom.fst G H).comp (fiber b).subtype
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective L (b (mk' K x))
    exact ⟨⟨(x, y), hy.symm⟩, rfl⟩
  have hk : ∀ z, p z = 1 → ∃ l, fiberRight b l = z := by
    intro z hz
    change z.val.1 = 1 at hz
    have h : b (mk' K z.val.1) = mk' L z.val.2 := z.property
    rw [hz, map_one, map_one] at h
    exact ⟨⟨z.val.2, (QuotientGroup.eq_one_iff _).mp h.symm⟩,
      Subtype.ext (Prod.ext hz.symm rfl)⟩
  obtain ⟨e, he⟩ := kernel_projection p r (fiberRight b) hp (fun _ => rfl) hk
    (fun z hz => (hr z).symm.trans hz) (fun c => ⟨c, hr c⟩)
  exact ⟨e, fun t => he t⟩

private theorem projects_right (a : K ≃* L) (b : (G ⧸ K) ≃* (H ⧸ L)) (r : fiber b →* L)
    (hr : ∀ x, r (fiberLeft b x) = (a x)⁻¹) :
    ∃ e : r.ker ≃* H, ∀ t : r.ker, e t = t.val.val.2 := by
  let p : fiber b →* H := (MonoidHom.snd G H).comp (fiber b).subtype
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective K (b.symm (mk' L y))
    have h : b (mk' K x) = mk' L y := by rw [hx, b.apply_symm_apply]
    exact ⟨⟨(x, y), h⟩, rfl⟩
  have hk : ∀ z, p z = 1 → ∃ k, fiberLeft b k = z := by
    intro z hz
    change z.val.2 = 1 at hz
    have h : b (mk' K z.val.1) = mk' L z.val.2 := z.property
    rw [hz, map_one, b.map_eq_one_iff] at h
    exact ⟨⟨z.val.1, (QuotientGroup.eq_one_iff _).mp h⟩,
      Subtype.ext (Prod.ext rfl hz.symm)⟩
  have hinj : ∀ z, r (fiberLeft b z) = 1 → z = 1 := by
    intro z hz
    have h1 : (a z)⁻¹ = 1 := (hr z).symm.trans hz
    apply a.injective
    rw [inv_eq_one.mp h1, map_one]
  have hsurj : ∀ c, ∃ z, r (fiberLeft b z) = c := by
    intro c
    refine ⟨a.symm c⁻¹, ?_⟩
    rw [hr, a.apply_symm_apply, inv_inv]
  obtain ⟨e, he⟩ := kernel_projection p r (fiberLeft b) hp (fun _ => rfl) hk hinj hsurj
  exact ⟨e, fun t => he t⟩

/-! ## Der Hauptsatz -/

/-- Seien K und L zentrale Untergruppen von G und H, die alle Quadrate
enthalten. Sind die Isomorphismen a der Kerne und b der Quotienten mit den
Kommutatoren verträglich und hat jedes x in G einen passenden Partner in H mit
passendem Quadrat, so gibt es einen Isomorphismus von G nach H, der a
fortsetzt und b induziert. -/
theorem exists_lift (hK : K ≤ Subgroup.center G) (hL : L ≤ Subgroup.center H)
    (a : K ≃* L) (b : (G ⧸ K) ≃* (H ⧸ L))
    (sqG : ∀ x : G, x ^ 2 ∈ K) (sqH : ∀ y : H, y ^ 2 ∈ L)
    (hsq : ∀ x : G, ∃ y : H, b (mk' K x) = mk' L y ∧
      a ⟨x ^ 2, sqG x⟩ = ⟨y ^ 2, sqH y⟩)
    (hcomm : ∀ (x x' : G) (y y' : H), b (mk' K x) = mk' L y → b (mk' K x') = mk' L y' →
      a ⟨⁅x, x'⁆, commutator_mem sqG x x'⟩ = ⟨⁅y, y'⁆, commutator_mem sqH y y'⟩) :
    ∃ e : G ≃* H, (∀ k : K, e (k : G) = (a k : H)) ∧
      ∀ x : G, b (mk' K x) = mk' L (e x) := by
  have hD : (diagonal a b).range.Normal := diagonal_normal hK hL a b
  obtain ⟨u, hu⟩ := retraction (quotient_comm a b sqG sqH hcomm)
    ((mk' (diagonal a b).range).comp (fiberRight b)) (diagonal_inj a b)
    (quotient_sq a b sqG sqH hsq)
  let r : fiber b →* L := u.comp (mk' (diagonal a b).range)
  have hr : ∀ y : L, r (fiberRight b y) = y := fun y => hu y
  -- Der Graph liegt im Kern der Retraktion
  have hd : ∀ k : K, r (diagonal a b k) = 1 := by
    intro k
    have h1 : mk' (diagonal a b).range (diagonal a b k) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨k, rfl⟩
    change u (mk' (diagonal a b).range (diagonal a b k)) = 1
    rw [h1, map_one]
  have hl : ∀ k : K, r (fiberLeft b k) = (a k)⁻¹ := by
    intro k
    have h1 : fiberLeft b k * fiberRight b (a k) = diagonal a b k := by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · exact mul_one (k : G)
      · exact one_mul (a k : H)
    have h2 := hd k
    rw [← h1, map_mul, hr] at h2
    exact mul_eq_one_iff_eq_inv.mp h2
  obtain ⟨e1, he1⟩ := projects_left b r hr
  obtain ⟨e2, he2⟩ := projects_right a b r hl
  -- Der Isomorphismus bildet die erste auf die zweite Komponente ab
  have he : ∀ t : r.ker, (e1.symm.trans e2) t.val.val.1 = t.val.val.2 := by
    intro t
    have h1 : e1.symm t.val.val.1 = t := by
      rw [← he1 t, e1.symm_apply_apply]
    change e2 (e1.symm t.val.val.1) = t.val.val.2
    rw [h1, he2 t]
  refine ⟨e1.symm.trans e2, ?_, ?_⟩
  · intro k
    exact he ⟨diagonal a b k, MonoidHom.mem_ker.mpr (hd k)⟩
  · intro x
    have h1 : (e1.symm x).val.val.1 = x :=
      (he1 (e1.symm x)).symm.trans (e1.apply_symm_apply x)
    have h2 := he (e1.symm x)
    have h3 : b (mk' K (e1.symm x).val.val.1) = mk' L (e1.symm x).val.val.2 :=
      (e1.symm x).val.property
    rw [h1] at h2 h3
    rw [h3, h2]

/-- Unter den Voraussetzungen des Hauptsatzes sind die Gruppen isomorph. -/
theorem nonempty_mulEquiv (hK : K ≤ Subgroup.center G) (hL : L ≤ Subgroup.center H)
    (a : K ≃* L) (b : (G ⧸ K) ≃* (H ⧸ L))
    (sqG : ∀ x : G, x ^ 2 ∈ K) (sqH : ∀ y : H, y ^ 2 ∈ L)
    (hsq : ∀ x : G, ∃ y : H, b (mk' K x) = mk' L y ∧
      a ⟨x ^ 2, sqG x⟩ = ⟨y ^ 2, sqH y⟩)
    (hcomm : ∀ (x x' : G) (y y' : H), b (mk' K x) = mk' L y → b (mk' K x') = mk' L y' →
      a ⟨⁅x, x'⁆, commutator_mem sqG x x'⟩ = ⟨⁅y, y'⁆, commutator_mem sqH y y'⟩) :
    Nonempty (G ≃* H) := by
  obtain ⟨e, _⟩ := exists_lift hK hL a b sqG sqH hsq hcomm
  exact ⟨e⟩

end Gruppen2048.CyclicLift
