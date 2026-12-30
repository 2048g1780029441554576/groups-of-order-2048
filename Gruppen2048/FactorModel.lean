module

public import Gruppen2048.Cocycle
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Gruppen aus normalisierten 2-Kozykeln

Zu einem normalisierten 2-Kozykel `f : Q → Q → A` mit Werten in einer
abelschen Gruppe `A` wird die zentrale Erweiterung auf den Paaren `(k, q)`
konstruiert. Das Produkt ist `(k, x) * (l, y) = (k * l * f x y, x * y)`.

Hauptergebnisse:

* `projection_ker`: Der Kern der Projektion ist das Bild von `A`.
* `ker_le_center`: Dieser Kern ist zentral.
* `card_model`: Die Ordnung ist das Produkt der Ordnungen von `A` und `Q`.
* `ker_elementary_iff`: Der Kern ist genau dann elementar, wenn `A` es ist.
* `iso_inducing_iff`: Isomorphiekriterium bei festen Isomorphismen auf
  Kern und Quotient.
-/

@[expose] public section

namespace Gruppen2048
namespace FactorModel

/-- Ein normalisierter 2-Kozykel mit trivialer Wirkung. -/
structure IsNormalizedCocycle {Q A : Type*} [Group Q] [CommGroup A]
    (f : Q → Q → A) : Prop where
  one_left : ∀ x, f 1 x = 1
  one_right : ∀ x, f x 1 = 1
  assoc : ∀ x y z, f x y * f (x * y) z = f y z * f x (y * z)

variable {Q A Q' A' : Type*} [Group Q] [CommGroup A] [Group Q'] [CommGroup A']
variable {f : Q → Q → A} {f' : Q' → Q' → A'}

section Rechnen

/-- Umordnung für das Assoziativgesetz. -/
theorem rearrange_assoc (a b c p q r s : A) (h : p * q = r * s) :
    a * b * p * c * q = a * (b * c * r) * s := by
  calc a * b * p * c * q = a * b * c * (p * q) := by ac_rfl
    _ = a * b * c * (r * s) := by rw [h]
    _ = a * (b * c * r) * s := by ac_rfl

/-- Kürzung für das Linksinverse. -/
theorem rearrange_inv (a p : A) : a⁻¹ * p⁻¹ * a * p = 1 := by
  rw [mul_right_comm a⁻¹ p⁻¹ a, inv_mul_cancel, one_mul, inv_mul_cancel]

/-- Umordnung für die Multiplikativität des Isomorphismus zu einer Kokette. -/
theorem rearrange_twist (k l p v s t r : A) (h : p * v = s * t * r) :
    k * l * p * v = k * s * (l * t) * r := by
  calc k * l * p * v = k * l * (p * v) := by ac_rfl
    _ = k * l * (s * t * r) := by rw [h]
    _ = k * s * (l * t) * r := by ac_rfl

/-- Jeder 2-Kozykel wird durch Division durch den konstanten Wert `f 1 1`
normalisiert. -/
theorem isNormalizedCocycle_normalize
    (h : ∀ x y z, f x y * f (x * y) z = f y z * f x (y * z)) :
    IsNormalizedCocycle (fun x y => f x y * (f 1 1)⁻¹) where
  one_left x := by
    have h1 := h 1 1 x
    rw [one_mul (1 : Q), one_mul x] at h1
    have h2 : f 1 1 = f 1 x := mul_right_cancel h1
    change f 1 x * (f 1 1)⁻¹ = 1
    rw [← h2, mul_inv_cancel]
  one_right x := by
    have h1 := h x 1 1
    rw [mul_one x, mul_one (1 : Q)] at h1
    have h2 : f x 1 = f 1 1 := mul_right_cancel h1
    change f x 1 * (f 1 1)⁻¹ = 1
    rw [h2, mul_inv_cancel]
  assoc x y z := by
    rw [mul_mul_mul_comm (f x y), h x y z, mul_mul_mul_comm (f y z)]

/-- Eine verträgliche 1-Kokette zwischen normalisierten Kozykeln ist
selbst normalisiert. -/
theorem cochain_one (hf : IsNormalizedCocycle f) (hf' : IsNormalizedCocycle f')
    (a : A ≃* A') (b : Q ≃* Q') {u : Q → A'}
    (hu : ∀ x y, a (f x y) * u (x * y) = u x * u y * f' (b x) (b y)) :
    u 1 = 1 := by
  have h := hu 1 1
  rw [hf.one_left, map_one a, map_one b, hf'.one_left, mul_one (1 : Q),
    one_mul, mul_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one (u 1)).symm)

end Rechnen

/-- Die Trägermenge der Erweiterung zum Kozykel `f`: Paare aus einem
Kernanteil `k` und einem Quotientenanteil `q`. -/
@[ext]
structure Model {Q A : Type*} [Group Q] [CommGroup A] {f : Q → Q → A}
    (hf : IsNormalizedCocycle f) where
  /-- Der Anteil im Kern. -/
  k : A
  /-- Der Anteil im Quotienten. -/
  q : Q

section Gruppe

variable {hf : IsNormalizedCocycle f}

instance instOneModel : One (Model hf) := ⟨⟨1, 1⟩⟩

instance instMulModel : Mul (Model hf) :=
  ⟨fun x y => ⟨x.k * y.k * f x.q y.q, x.q * y.q⟩⟩

instance instInvModel : Inv (Model hf) :=
  ⟨fun x => ⟨x.k⁻¹ * (f x.q⁻¹ x.q)⁻¹, x.q⁻¹⟩⟩

theorem model_mul_assoc (x y z : Model hf) : x * y * z = x * (y * z) := by
  refine Model.ext ?_ ?_
  · change x.k * y.k * f x.q y.q * z.k * f (x.q * y.q) z.q =
      x.k * (y.k * z.k * f y.q z.q) * f x.q (y.q * z.q)
    exact rearrange_assoc _ _ _ _ _ _ _ (hf.assoc x.q y.q z.q)
  · change x.q * y.q * z.q = x.q * (y.q * z.q)
    exact mul_assoc _ _ _

theorem model_one_mul (x : Model hf) : 1 * x = x := by
  refine Model.ext ?_ ?_
  · change 1 * x.k * f 1 x.q = x.k
    rw [hf.one_left, one_mul, mul_one]
  · change 1 * x.q = x.q
    exact one_mul _

theorem model_mul_one (x : Model hf) : x * 1 = x := by
  refine Model.ext ?_ ?_
  · change x.k * 1 * f x.q 1 = x.k
    rw [hf.one_right, mul_one, mul_one]
  · change x.q * 1 = x.q
    exact mul_one _

theorem model_inv_mul (x : Model hf) : x⁻¹ * x = 1 := by
  refine Model.ext ?_ ?_
  · change x.k⁻¹ * (f x.q⁻¹ x.q)⁻¹ * x.k * f x.q⁻¹ x.q = 1
    exact rearrange_inv _ _
  · change x.q⁻¹ * x.q = 1
    exact inv_mul_cancel _

/-- Die Gruppenstruktur zum normalisierten Kozykel `f`. -/
instance instGroupModel : Group (Model hf) where
  mul_assoc := model_mul_assoc
  one_mul := model_one_mul
  mul_one := model_mul_one
  inv_mul_cancel := model_inv_mul

@[simp] theorem one_k : (1 : Model hf).k = 1 := rfl

@[simp] theorem one_q : (1 : Model hf).q = 1 := rfl

@[simp] theorem mul_k (x y : Model hf) :
    (x * y).k = x.k * y.k * f x.q y.q := rfl

@[simp] theorem mul_q (x y : Model hf) : (x * y).q = x.q * y.q := rfl

@[simp] theorem inv_k (x : Model hf) :
    (x⁻¹).k = x.k⁻¹ * (f x.q⁻¹ x.q)⁻¹ := rfl

@[simp] theorem inv_q (x : Model hf) : (x⁻¹).q = x.q⁻¹ := rfl

end Gruppe

section Erweiterung

variable (hf : IsNormalizedCocycle f)

/-- Die kanonische Einbettung von `A`. -/
def inclusion : A →* Model hf where
  toFun a := ⟨a, 1⟩
  map_one' := rfl
  map_mul' a b := by
    refine Model.ext ?_ ?_
    · change a * b = a * b * f 1 1
      rw [hf.one_left, mul_one]
    · change (1 : Q) = 1 * 1
      rw [one_mul]

/-- Die Projektion auf `Q`. -/
def projection : Model hf →* Q where
  toFun x := x.q
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Der kanonische Vertreter eines Elements von `Q`. -/
def lift (x : Q) : Model hf := ⟨1, x⟩

@[simp] theorem inclusion_k (a : A) : (inclusion hf a).k = a := rfl

@[simp] theorem inclusion_q (a : A) : (inclusion hf a).q = 1 := rfl

@[simp] theorem projection_apply (x : Model hf) : projection hf x = x.q := rfl

@[simp] theorem lift_k (x : Q) : (lift hf x).k = 1 := rfl

@[simp] theorem lift_q (x : Q) : (lift hf x).q = x := rfl

theorem inclusion_injective : Function.Injective (inclusion hf) := by
  intro a b h
  have h' := congrArg (fun z : Model hf => z.k) h
  exact h'

theorem projection_surjective : Function.Surjective (projection hf) := by
  intro x
  exact ⟨lift hf x, rfl⟩

/-- Jedes Element ist das Produkt aus Kernanteil und kanonischem Vertreter. -/
theorem inclusion_mul_lift (x : Model hf) :
    inclusion hf x.k * lift hf x.q = x := by
  refine Model.ext ?_ ?_
  · change x.k * 1 * f 1 x.q = x.k
    rw [hf.one_left, mul_one, mul_one]
  · change 1 * x.q = x.q
    exact one_mul _

/-- Der Kozykel beschreibt das Produkt der kanonischen Vertreter. -/
theorem lift_mul_lift (x y : Q) :
    lift hf x * lift hf y = inclusion hf (f x y) * lift hf (x * y) := by
  refine Model.ext ?_ ?_
  · change 1 * 1 * f x y = f x y * 1 * f 1 (x * y)
    rw [hf.one_left, one_mul, one_mul, mul_one, mul_one]
  · change x * y = 1 * (x * y)
    exact (one_mul _).symm

/-- Der Kern der Projektion ist das Bild der Einbettung. -/
theorem projection_ker : (projection hf).ker = (inclusion hf).range := by
  refine Subgroup.ext fun x => ⟨?_, ?_⟩
  · intro hx
    have hq : x.q = 1 := MonoidHom.mem_ker.mp hx
    exact MonoidHom.mem_range.mpr ⟨x.k, Model.ext rfl hq.symm⟩
  · intro hx
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hx
    exact MonoidHom.mem_ker.mpr rfl

theorem inclusion_mem_ker (a : A) : inclusion hf a ∈ (projection hf).ker :=
  MonoidHom.mem_ker.mpr rfl

/-- Der Kern der Projektion ist zentral. -/
theorem ker_le_center :
    (projection hf).ker ≤ Subgroup.center (Model hf) := by
  intro x hx
  have hq : x.q = 1 := MonoidHom.mem_ker.mp hx
  rw [Subgroup.mem_center_iff]
  intro g
  refine Model.ext ?_ ?_
  · change g.k * x.k * f g.q x.q = x.k * g.k * f x.q g.q
    rw [hq, hf.one_left, hf.one_right, mul_comm g.k x.k]
  · change g.q * x.q = x.q * g.q
    rw [hq, mul_one, one_mul]

/-- Das Bild der Einbettung ist zentral. -/
theorem range_le_center :
    (inclusion hf).range ≤ Subgroup.center (Model hf) := by
  rw [← projection_ker]
  exact ker_le_center hf

/-- Die Gruppe `A` ist isomorph zum Kern der Projektion. -/
def kernelEquiv : A ≃* (projection hf).ker where
  toFun a := ⟨inclusion hf a, inclusion_mem_ker hf a⟩
  invFun x := x.1.k
  left_inv _ := rfl
  right_inv x := by
    have hq : x.1.q = 1 := MonoidHom.mem_ker.mp x.2
    exact Subtype.ext (Model.ext rfl hq.symm)
  map_mul' a b := Subtype.ext (map_mul (inclusion hf) a b)

/-- Der Quotient nach dem Kern ist isomorph zu `Q`. -/
noncomputable def quotientEquiv : (Model hf ⧸ (projection hf).ker) ≃* Q :=
  QuotientGroup.quotientKerEquivOfSurjective (projection hf)
    (projection_surjective hf)

/-- Die Trägermenge als Produktmenge. -/
def equivProd : Model hf ≃ A × Q where
  toFun x := (x.k, x.q)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteModel [Finite A] [Finite Q] : Finite (Model hf) :=
  Finite.of_equiv (A × Q) (equivProd hf).symm

/-- Die Ordnung der konstruierten Gruppe. -/
theorem card_model : Nat.card (Model hf) = Nat.card A * Nat.card Q := by
  rw [Nat.card_congr (equivProd hf), Nat.card_prod]

/-- Die Ordnung des Kerns. -/
theorem card_ker : Nat.card (projection hf).ker = Nat.card A :=
  (Nat.card_congr (kernelEquiv hf).toEquiv).symm

/-- Hat `A` den Exponenten höchstens zwei, so auch der Kern. -/
theorem ker_elementary (h : ∀ a : A, a ^ 2 = 1) :
    ∀ x ∈ (projection hf).ker, x ^ 2 = 1 := by
  intro x hx
  rw [projection_ker] at hx
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hx
  rw [← map_pow, h, map_one]

/-- Der Kern hat genau dann Exponenten höchstens zwei, wenn dies für `A` gilt. -/
theorem ker_elementary_iff :
    (∀ x ∈ (projection hf).ker, x ^ 2 = 1) ↔ ∀ a : A, a ^ 2 = 1 := by
  refine ⟨fun h a => ?_, ker_elementary hf⟩
  apply inclusion_injective hf
  rw [map_pow, map_one]
  exact h _ (inclusion_mem_ker hf a)

end Erweiterung

section Isomorphismen

variable {hf : IsNormalizedCocycle f} {hf' : IsNormalizedCocycle f'}

/-- Ein Isomorphismus der Modelle induziert `a` auf dem Kern und `b` auf dem
Quotienten. -/
structure Induces (a : A ≃* A') (b : Q ≃* Q') (e : Model hf ≃* Model hf') :
    Prop where
  on_kernel : ∀ k : A, e (inclusion hf k) = inclusion hf' (a k)
  on_quotient : ∀ x : Model hf, projection hf' (e x) = b (projection hf x)

/-- Ein Isomorphismus, der `a` und `b` induziert, bildet Kern auf Kern ab. -/
theorem Induces.map_ker {a : A ≃* A'} {b : Q ≃* Q'} {e : Model hf ≃* Model hf'}
    (he : Induces a b e) :
    (projection hf).ker.map e.toMonoidHom = (projection hf').ker := by
  refine Subgroup.ext fun y => ⟨?_, ?_⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    have hq : projection hf x = 1 := MonoidHom.mem_ker.mp hx
    have h : projection hf' (e x) = 1 := by
      rw [he.on_quotient, hq, map_one]
    exact MonoidHom.mem_ker.mpr h
  · intro hy
    rw [projection_ker] at hy
    obtain ⟨l, rfl⟩ := MonoidHom.mem_range.mp hy
    refine Subgroup.mem_map.mpr
      ⟨inclusion hf (a.symm l), inclusion_mem_ker hf _, ?_⟩
    change e (inclusion hf (a.symm l)) = inclusion hf' l
    rw [he.on_kernel, a.apply_symm_apply]

/-- Der Isomorphismus `(k, x) ↦ (a k * u x, b x)` zu einer verträglichen
1-Kokette `u`. -/
def isoOfCochain (hf : IsNormalizedCocycle f) (hf' : IsNormalizedCocycle f')
    (a : A ≃* A') (b : Q ≃* Q') (u : Q → A')
    (hu : ∀ x y, a (f x y) * u (x * y) = u x * u y * f' (b x) (b y)) :
    Model hf ≃* Model hf' where
  toFun x := ⟨a x.k * u x.q, b x.q⟩
  invFun y := ⟨a.symm (y.k * (u (b.symm y.q))⁻¹), b.symm y.q⟩
  left_inv := by
    intro x
    refine Model.ext ?_ ?_
    · change a.symm (a x.k * u x.q * (u (b.symm (b x.q)))⁻¹) = x.k
      rw [b.symm_apply_apply, mul_inv_cancel_right, a.symm_apply_apply]
    · change b.symm (b x.q) = x.q
      exact b.symm_apply_apply _
  right_inv := by
    intro y
    refine Model.ext ?_ ?_
    · change a (a.symm (y.k * (u (b.symm y.q))⁻¹)) * u (b.symm y.q) = y.k
      rw [a.apply_symm_apply, inv_mul_cancel_right]
    · change b (b.symm y.q) = y.q
      exact b.apply_symm_apply _
  map_mul' := by
    intro x y
    refine Model.ext ?_ ?_
    · change a (x.k * y.k * f x.q y.q) * u (x.q * y.q) =
        a x.k * u x.q * (a y.k * u y.q) * f' (b x.q) (b y.q)
      rw [map_mul a, map_mul a]
      exact rearrange_twist _ _ _ _ _ _ _ (hu x.q y.q)
    · change b (x.q * y.q) = b x.q * b y.q
      exact map_mul b _ _

/-- Der Isomorphismus zu einer Kokette induziert die vorgegebenen Abbildungen. -/
theorem isoOfCochain_induces (hf : IsNormalizedCocycle f)
    (hf' : IsNormalizedCocycle f') (a : A ≃* A') (b : Q ≃* Q') (u : Q → A')
    (hu : ∀ x y, a (f x y) * u (x * y) = u x * u y * f' (b x) (b y)) :
    Induces a b (isoOfCochain hf hf' a b u hu) where
  on_kernel k := by
    refine Model.ext ?_ ?_
    · change a k * u 1 = a k
      rw [cochain_one hf hf' a b hu, mul_one]
    · change b 1 = 1
      exact map_one b
  on_quotient _ := rfl

/-- Die 1-Kokette eines Isomorphismus: der Kernanteil des Bildes der
kanonischen Vertreter. -/
def cochainOfIso (e : Model hf ≃* Model hf') (x : Q) : A' :=
  (e (lift hf x)).k

/-- Die Kokette eines Isomorphismus, der `a` und `b` induziert, erfüllt die
Verträglichkeitsgleichung. -/
theorem cochainOfIso_spec {a : A ≃* A'} {b : Q ≃* Q'}
    {e : Model hf ≃* Model hf'} (he : Induces a b e) (x y : Q) :
    a (f x y) * cochainOfIso e (x * y) =
      cochainOfIso e x * cochainOfIso e y * f' (b x) (b y) := by
  have hq : ∀ z : Q, (e (lift hf z)).q = b z := fun z =>
    he.on_quotient (lift hf z)
  have h1 : inclusion hf' (a (f x y)) * e (lift hf (x * y)) =
      e (lift hf x) * e (lift hf y) := by
    rw [← he.on_kernel, ← map_mul e, ← map_mul e, lift_mul_lift hf x y]
  have h2 := congrArg (fun z : Model hf' => z.k) h1
  change a (f x y) * (e (lift hf (x * y))).k * f' 1 (e (lift hf (x * y))).q =
    (e (lift hf x)).k * (e (lift hf y)).k *
      f' (e (lift hf x)).q (e (lift hf y)).q at h2
  rw [hf'.one_left, mul_one, hq x, hq y] at h2
  exact h2

/-- Jeder Isomorphismus, der `a` und `b` induziert, entsteht aus seiner
Kokette. -/
theorem isoOfCochain_cochainOfIso {a : A ≃* A'} {b : Q ≃* Q'}
    {e : Model hf ≃* Model hf'} (he : Induces a b e) :
    isoOfCochain hf hf' a b (cochainOfIso e) (cochainOfIso_spec he) = e := by
  refine MulEquiv.ext fun x => ?_
  have hx : e x = inclusion hf' (a x.k) * e (lift hf x.q) := by
    rw [← he.on_kernel, ← map_mul e, inclusion_mul_lift hf x]
  refine Eq.trans ?_ hx.symm
  refine Model.ext ?_ ?_
  · change a x.k * (e (lift hf x.q)).k =
      a x.k * (e (lift hf x.q)).k * f' 1 (e (lift hf x.q)).q
    rw [hf'.one_left, mul_one]
  · change b x.q = 1 * (e (lift hf x.q)).q
    have hq : (e (lift hf x.q)).q = b x.q := he.on_quotient (lift hf x.q)
    rw [hq, one_mul]

/-- Isomorphiekriterium: Zu festen Isomorphismen `a` und `b` gibt es genau
dann einen Isomorphismus der Modelle, der `a` und `b` induziert, wenn eine
1-Kokette `u` die beiden Kozykel ineinander überführt. -/
theorem iso_inducing_iff (hf : IsNormalizedCocycle f)
    (hf' : IsNormalizedCocycle f') (a : A ≃* A') (b : Q ≃* Q') :
    (∃ e : Model hf ≃* Model hf', Induces a b e) ↔
      ∃ u : Q → A',
        ∀ x y, a (f x y) * u (x * y) = u x * u y * f' (b x) (b y) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨cochainOfIso e, cochainOfIso_spec he⟩
  · rintro ⟨u, hu⟩
    exact ⟨isoOfCochain hf hf' a b u hu, isoOfCochain_induces hf hf' a b u hu⟩

/-- Hinreichende Bedingung in der Form des Kriteriums `extension_iso_iff`:
Eine verträgliche Kokette liefert einen Isomorphismus, der den Kern auf den
Kern abbildet. -/
theorem exists_iso_map_ker (hf : IsNormalizedCocycle f)
    (hf' : IsNormalizedCocycle f') (a : A ≃* A') (b : Q ≃* Q') (u : Q → A')
    (hu : ∀ x y, a (f x y) * u (x * y) = u x * u y * f' (b x) (b y)) :
    ∃ e : Model hf ≃* Model hf',
      (projection hf).ker.map e.toMonoidHom = (projection hf').ker :=
  ⟨isoOfCochain hf hf' a b u hu,
    (isoOfCochain_induces hf hf' a b u hu).map_ker⟩

end Isomorphismen

end FactorModel
end Gruppen2048
