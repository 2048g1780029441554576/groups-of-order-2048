module

public import Gruppen2048.CubicProduct

/-!
# Surjektivität der dualen Form

Jede symmetrische Bilinearform auf den Kovektoren stammt von einem
Kowert auf den Koeffizientenspalten. Das Urbild wird explizit angegeben:
Man summiert die Koeffizienten, gewichtet mit den Werten der Form auf
den geordneten Paaren von Koordinatenformen. Zusammen mit der
Injektivität erhält man eine Äquivalenz zwischen Duale Koeffizientenn und
symmetrischen Bilinearformen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-- Der Koeffizientenvektor, der nur beim Paar `p` den Wert Eins hat. -/
def pairUnit (p : Pair d) : Pair d → Vec 1 :=
  fun q => fromField (if q.val = p.val then (1 : F) else 0)

/-- Das Produkt zweier geordneter Koordinatenformen ist der zugehörige
Einheitsvektor der Koeffizienten. -/
theorem productCol_coordForm (p : Pair d) :
    productCol (coordForm p.val.1) (coordForm p.val.2) = pairUnit p := by
  apply diag_injective
  funext x
  rw [diag_productCol]
  symm
  change ∑ q : Pair d, (x q.val.1 * x q.val.2) • pairUnit p q =
    fromField (x p.val.1 * x p.val.2)
  rw [Fintype.sum_eq_single p]
  · funext i
    change (x p.val.1 * x p.val.2) * (if p.val = p.val then (1 : F) else 0) =
      x p.val.1 * x p.val.2
    rw [ite_eq_left rfl, mul_one]
  · intro q hq
    have hv : ¬ q.val = p.val := fun hv => hq (Subtype.ext hv)
    change (x q.val.1 * x q.val.2) •
      fromField (if q.val = p.val then (1 : F) else 0) = 0
    rw [ite_eq_right hv, map_zero, smul_zero]

/-- Jeder Kovektor ist die Summe der Koordinatenformen, gewichtet mit
seinen Werten auf den Einheitsvektoren. -/
theorem covec_eq_sum (l : Covec d) :
    l = ∑ i : Fin d, l (unit i) • coordForm i := by
  apply LinearMap.ext
  intro x
  have hx : (∑ i : Fin d, x i • unit i) = x := by
    funext j
    rw [Finset.sum_apply, Fintype.sum_eq_single j]
    · simp [unit]
    · intro i hij
      simp [unit, hij]
  calc
    l x = l (∑ i : Fin d, x i • unit i) := by rw [hx]
    _ = ∑ i : Fin d, x i * l (unit i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_smul, smul_eq_mul]
    _ = (∑ i : Fin d, l (unit i) • coordForm i) x := by
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [LinearMap.smul_apply, smul_eq_mul]
      exact mul_comm _ _

/-- Lineare Funktionale auf den Kovektoren sind durch ihre Werte auf den
Koordinatenformen bestimmt. -/
theorem functional_ext_coordForm (C D : Module.Dual F (Covec d))
    (h : ∀ j : Fin d, C (coordForm j) = D (coordForm j)) : C = D := by
  apply LinearMap.ext
  intro m
  rw [covec_eq_sum m, map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [map_smul, map_smul, h j]

/-- Bilinearformen auf den Kovektoren sind durch ihre Werte auf Paaren
von Koordinatenformen bestimmt. -/
theorem form_ext_coordForm (A B : Covec d →ₗ[F] Module.Dual F (Covec d))
    (h : ∀ i j : Fin d,
      A (coordForm i) (coordForm j) = B (coordForm i) (coordForm j)) :
    A = B := by
  apply LinearMap.ext
  intro l
  rw [covec_eq_sum l, map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul, map_smul, functional_ext_coordForm _ _ (h i)]

/-- Der Kowert zu einer Bilinearform. Verwendet werden nur die Werte auf
geordneten Paaren von Koordinatenformen. -/
def ofForm (Y : Covec d →ₗ[F] Module.Dual F (Covec d)) : Coval d where
  toFun a := ∑ p : Pair d,
    toField (a p) * Y (coordForm p.val.1) (coordForm p.val.2)
  map_add' a b := by
    change (∑ p : Pair d,
        toField ((a + b) p) * Y (coordForm p.val.1) (coordForm p.val.2)) =
      (∑ p : Pair d,
        toField (a p) * Y (coordForm p.val.1) (coordForm p.val.2)) +
      ∑ p : Pair d,
        toField (b p) * Y (coordForm p.val.1) (coordForm p.val.2)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [Pi.add_apply, map_add, add_mul]
  map_smul' r a := by
    change (∑ p : Pair d,
        toField ((r • a) p) * Y (coordForm p.val.1) (coordForm p.val.2)) =
      r * ∑ p : Pair d,
        toField (a p) * Y (coordForm p.val.1) (coordForm p.val.2)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [Pi.smul_apply, map_smul, smul_eq_mul, mul_assoc]

theorem ofForm_apply (Y : Covec d →ₗ[F] Module.Dual F (Covec d))
    (a : Pair d → Vec 1) :
    ofForm Y a = ∑ p : Pair d,
      toField (a p) * Y (coordForm p.val.1) (coordForm p.val.2) := rfl

/-- Auf den Produkten geordneter Koordinatenformen nimmt der Kowert den
vorgegebenen Wert an. Hierfür ist keine Symmetrie nötig. -/
theorem ofForm_productCol (Y : Covec d →ₗ[F] Module.Dual F (Covec d))
    (p : Pair d) :
    ofForm Y (productCol (coordForm p.val.1) (coordForm p.val.2)) =
      Y (coordForm p.val.1) (coordForm p.val.2) := by
  rw [productCol_coordForm p, ofForm_apply, Fintype.sum_eq_single p]
  · change toField (fromField (if p.val = p.val then (1 : F) else 0)) *
      Y (coordForm p.val.1) (coordForm p.val.2) =
        Y (coordForm p.val.1) (coordForm p.val.2)
    rw [ite_eq_left rfl, toField_from, one_mul]
  · intro q hq
    have hv : ¬ q.val = p.val := fun hv => hq (Subtype.ext hv)
    change toField (fromField (if q.val = p.val then (1 : F) else 0)) *
      Y (coordForm q.val.1) (coordForm q.val.2) = 0
    rw [ite_eq_right hv, toField_from, zero_mul]

/-- Für symmetrische Formen ist `ofForm` ein Rechtsinverses von `dualForm`. -/
theorem dualForm_ofForm (Y : Covec d →ₗ[F] Module.Dual F (Covec d))
    (h : ∀ l m, Y l m = Y m l) : dualForm (ofForm Y) = Y := by
  apply form_ext_coordForm
  intro i j
  rcases le_total i j with hij | hji
  · rw [dualForm_apply]
    exact ofForm_productCol Y ⟨(i, j), hij⟩
  · rw [dualForm_symm (ofForm Y) (coordForm i) (coordForm j),
      h (coordForm i) (coordForm j), dualForm_apply]
    exact ofForm_productCol Y ⟨(j, i), hji⟩

/-- Jede symmetrische Bilinearform auf den Kovektoren ist eine duale Form. -/
theorem dualForm_surj (Y : Covec d →ₗ[F] Module.Dual F (Covec d))
    (h : ∀ l m, Y l m = Y m l) : ∃ y : Coval d, dualForm y = Y :=
  ⟨ofForm Y, dualForm_ofForm Y h⟩

/-- Das Bild von `dualForm` besteht genau aus den symmetrischen Formen. -/
theorem exists_dualForm_iff (Y : Covec d →ₗ[F] Module.Dual F (Covec d)) :
    (∃ y : Coval d, dualForm y = Y) ↔ ∀ l m, Y l m = Y m l := by
  constructor
  · rintro ⟨y, rfl⟩ l m
    exact dualForm_symm y l m
  · exact dualForm_surj Y

/-- `ofForm` ist auch linksinvers zu `dualForm`. -/
theorem ofForm_dualForm (y : Coval d) : ofForm (dualForm y) = y :=
  dualForm_injective (dualForm_ofForm (dualForm y) (dualForm_symm y))

/-- Duale Koeffizienten entsprechen umkehrbar eindeutig den symmetrischen
Bilinearformen auf den Kovektoren. -/
def dualFormEquiv : Coval d ≃
    {Y : Covec d →ₗ[F] Module.Dual F (Covec d) // ∀ l m, Y l m = Y m l} where
  toFun y := ⟨dualForm y, dualForm_symm y⟩
  invFun Y := ofForm Y.val
  left_inv y := ofForm_dualForm y
  right_inv Y := Subtype.ext (dualForm_ofForm Y.val Y.property)

end Gruppen2048.Binary.Third
