module

public import Gruppen2048.CubicDualCount
public import Mathlib.Tactic.Ring

/-!
# Produkte von Linearformen als Koeffizientenspalten

Das Produkt zweier Linearformen ist eine skalarwertige quadratische Abbildung.
Ihre Koeffizienten `productCol l m` hängen bilinear und symmetrisch von den
beiden Linearformen ab, und die Produkte der Koordinatenformen erzeugen alle
Koeffizientenspalten. Jede Linearform auf den Koeffizienten ist daher durch
ihre symmetrische Bilinearform `dualForm` eindeutig bestimmt.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

/-- Linearformen auf dem Grundraum. -/
abbrev Covec (d : ℕ) := Module.Dual F (Vec d)

/-- Linearformen auf den skalarwertigen Koeffizientenspalten. -/
abbrev Coval (d : ℕ) := Module.Dual F (Pair d → Vec 1)

/-- Ein Skalar als Vektor der Länge eins. -/
def fromField : F →ₗ[F] Vec 1 where
  toFun t := fun _ => t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Die Koeffizienten des Produkts zweier Linearformen. -/
def productCol (l m : Covec d) : Pair d → Vec 1 :=
  columns (fun x => fromField (l x * m x))

/-- Die Koordinatenform zum Index `i`. -/
def coordForm (i : Fin d) : Covec d := LinearMap.proj i

theorem toField_from (t : F) : toField (fromField t) = t := rfl

/-- Die quadratische Abbildung ist additiv in den Koeffizienten. -/
private theorem diag_plus (a b : Pair d → Vec 1) (x : Vec d) :
    diag (a + b) x = diag a x + diag b x := by
  simp only [diag, bil, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Die quadratische Abbildung ist homogen in den Koeffizienten. -/
private theorem diag_scale (c : F) (a : Pair d → Vec 1) (x : Vec d) :
    diag (c • a) x = c • diag a x := by
  change (∑ p : Pair d, (x p.val.1 * x p.val.2) • (c • a p)) =
    c • ∑ p : Pair d, (x p.val.1 * x p.val.2) • a p
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => smul_comm _ _ _

/-- Die quadratische Abbildung einer Summe von Koeffizientenspalten. -/
private theorem diag_total (f : Pair d → Pair d → Vec 1) (x : Vec d) :
    diag (∑ p : Pair d, f p) x = ∑ p : Pair d, diag (f p) x := by
  let L : (Pair d → Vec 1) →ₗ[F] Vec 1 :=
    { toFun := fun a => diag a x
      map_add' := fun a b => diag_plus a b x
      map_smul' := fun c a => diag_scale c a x }
  exact map_sum L f Finset.univ

/-- Die Spalte `productCol l m` stellt tatsächlich das Produkt dar. -/
theorem diag_productCol (l m : Covec d) (x : Vec d) :
    diag (productCol l m) x = fromField (l x * m x) := by
  have h0 : (fun x : Vec d => fromField (l x * m x)) 0 = 0 := by
    funext i
    change l 0 * m 0 = (0 : F)
    rw [map_zero l, zero_mul]
  have hpol : ∀ x y z : Vec d,
      pol (fun x : Vec d => fromField (l x * m x)) (x + y) z =
        pol (fun x : Vec d => fromField (l x * m x)) x z +
          pol (fun x : Vec d => fromField (l x * m x)) y z := by
    intro x y z
    funext i
    change l (x + y + z) * m (x + y + z) - l (x + y) * m (x + y) - l z * m z =
      (l (x + z) * m (x + z) - l x * m x - l z * m z) +
        (l (y + z) * m (y + z) - l y * m y - l z * m z)
    simp only [map_add]
    ring
  exact congrFun (reconstruct (fun x : Vec d => fromField (l x * m x)) h0 hpol) x

/-- Das Produkt ist symmetrisch. -/
theorem productCol_symm (l m : Covec d) : productCol l m = productCol m l := by
  apply diag_injective
  funext x
  rw [diag_productCol, diag_productCol, mul_comm (l x) (m x)]

/-- Das Produkt ist im ersten Argument additiv. -/
theorem productCol_add (l m n : Covec d) :
    productCol (l + m) n = productCol l n + productCol m n := by
  apply diag_injective
  funext x
  rw [diag_productCol, diag_plus, diag_productCol, diag_productCol]
  funext i
  change (l x + m x) * n x = l x * n x + m x * n x
  exact add_mul _ _ _

/-- Das Produkt ist im zweiten Argument additiv. -/
theorem productCol_add_right (l m n : Covec d) :
    productCol l (m + n) = productCol l m + productCol l n := by
  rw [productCol_symm l (m + n), productCol_add, productCol_symm m l,
    productCol_symm n l]

/-- Das Produkt ist im ersten Argument homogen. -/
theorem productCol_smul (c : F) (l m : Covec d) :
    productCol (c • l) m = c • productCol l m := by
  apply diag_injective
  funext x
  rw [diag_productCol, diag_scale, diag_productCol]
  funext i
  change c * l x * m x = c * (l x * m x)
  exact mul_assoc _ _ _

/-- Das Produkt ist im zweiten Argument homogen. -/
theorem productCol_smul_right (c : F) (l m : Covec d) :
    productCol l (c • m) = c • productCol l m := by
  rw [productCol_symm l (c • m), productCol_smul, productCol_symm m l]

/-- Die Bilinearform auf den Linearformen zu einem dualen Koeffizientenvektor. -/
def dualForm (y : Coval d) : Covec d →ₗ[F] Module.Dual F (Covec d) where
  toFun l :=
    { toFun := fun m => y (productCol l m)
      map_add' := by
        intro m n
        change y (productCol l (m + n)) = y (productCol l m) + y (productCol l n)
        rw [productCol_add_right, map_add]
      map_smul' := by
        intro c m
        change y (productCol l (c • m)) = c • y (productCol l m)
        rw [productCol_smul_right, map_smul] }
  map_add' := by
    intro l m
    apply LinearMap.ext
    intro n
    change y (productCol (l + m) n) = y (productCol l n) + y (productCol m n)
    rw [productCol_add, map_add]
  map_smul' := by
    intro c l
    apply LinearMap.ext
    intro n
    change y (productCol (c • l) n) = c • y (productCol l n)
    rw [productCol_smul, map_smul]

theorem dualForm_apply (y : Coval d) (l m : Covec d) :
    dualForm y l m = y (productCol l m) := rfl

/-- Die zugehörige Bilinearform ist symmetrisch. -/
theorem dualForm_symm (y : Coval d) (l m : Covec d) :
    dualForm y l m = dualForm y m l := by
  rw [dualForm_apply, dualForm_apply, productCol_symm l m]

/-- Jede Koeffizientenspalte ist eine Summe von Produkten der Koordinatenformen. -/
theorem productCol_sum (a : Pair d → Vec 1) :
    a = ∑ p : Pair d,
      toField (a p) • productCol (coordForm p.val.1) (coordForm p.val.2) := by
  apply diag_injective
  funext x
  rw [diag_total]
  change (∑ p : Pair d, (x p.val.1 * x p.val.2) • a p) = _
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [diag_scale, diag_productCol]
  apply toField_inj
  change x p.val.1 * x p.val.2 * toField (a p) =
    toField (a p) * (x p.val.1 * x p.val.2)
  exact mul_comm _ _

/-- Ein dualer Koeffizientenvektor ist durch seine Bilinearform bestimmt. -/
theorem dualForm_injective : Function.Injective (dualForm (d := d)) := by
  intro y z h
  have hp (l m : Covec d) : y (productCol l m) = z (productCol l m) := by
    rw [← dualForm_apply, ← dualForm_apply, h]
  apply LinearMap.ext
  intro a
  rw [productCol_sum a, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, hp]

end Gruppen2048.Binary.Third
