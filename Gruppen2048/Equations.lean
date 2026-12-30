module

public import Gruppen2048.Burnside

/-!
# Lineare Fixpunktgleichungen auf den Koeffizienten

Eine Spalte gehört zu einem Paar (i,j) mit i ≤ j. Für i = j liest man
einen Funktionswert ab, für i < j einen Wert der Polarform. Der lineare
Operator `constraintMap b a` bildet die Spalten von q auf die Spalten von
x ↦ a(q(x)) − q(b(x)) ab. Sein Kern parametrisiert die Fixpunkte, auch
wenn die Werte von q den Zielraum nicht erzeugen.
-/

@[expose] public section

namespace Gruppen2048.Binary

variable {d k : ℕ}

theorem diag_law (c : Pair d → Vec k) : QuadLaw (diag c) :=
  ⟨by simp [diag, bil], pol_diag_add c⟩

/-- Die Auswertung auf den Basisvektoren und Basispaaren liefert die
ursprünglichen Spalten, auch bei linear abhängigen Zeilen. -/
theorem columns_diag (c : Pair d → Vec k) : columns (diag c) = c := by
  funext p
  rcases p with ⟨⟨i, j⟩, hij⟩
  dsimp only [columns]
  split
  · subst j
    exact bil_unit_le c i i le_rfl
  · next hne =>
      rw [pol_diag, bil_unit_le c i j hij, bil_unit_gt c j i (lt_of_le_of_ne hij hne), add_zero]

theorem diag_injective : Function.Injective (diag (d := d) (k := k)) :=
  Function.LeftInverse.injective (g := columns) columns_diag

/-- Die Koeffizienten und die quadratischen Abbildungen entsprechen
einander ohne jede Rangbedingung. -/
def coefficientEquiv (d k : ℕ) : (Pair d → Vec k) ≃ AllMaps d k where
  toFun c := ⟨diag c, diag_law c⟩
  invFun q := columns q.val
  left_inv := columns_diag
  right_inv q := Subtype.ext (reconstruct q.val q.property.1 q.property.2)

def diagLinear : (Pair d → Vec k) →ₗ[F] (Vec d → Vec k) where
  toFun := diag
  map_add' c u := by
    funext x
    simp only [diag, bil, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext x
    simp only [diag, bil, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

def columnsLinear : (Vec d → Vec k) →ₗ[F] (Pair d → Vec k) where
  toFun := columns
  map_add' q r := by
    funext p
    simp only [columns, pol, Pi.add_apply, add_sub_add_comm]
    split <;> rfl
  map_smul' t q := by
    funext p
    simp only [columns, pol, Pi.smul_apply, RingHom.id_apply]
    split <;> simp only [smul_sub]

def constraintDifference (b : BasisChange d) (a : BasisChange k) :
    (Vec d → Vec k) →ₗ[F] (Vec d → Vec k) where
  toFun q x := a (q x) - q (b x)
  map_add' q r := by
    funext x
    simp only [Pi.add_apply, map_add, add_sub_add_comm]
  map_smul' t q := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_sub]

/-- Der lineare Operator für die Gleichung a ∘ q = q ∘ b in der Basis
der Monome xᵢxⱼ mit i ≤ j. -/
noncomputable def constraintMap (b : BasisChange d) (a : BasisChange k) :
    (Pair d → Vec k) →ₗ[F] (Pair d → Vec k) :=
  columnsLinear.comp ((constraintDifference b a).comp diagLinear)

theorem constraintMap_apply (b : BasisChange d) (a : BasisChange k)
    (c : Pair d → Vec k) (p : Pair d) :
    constraintMap b a c p = columns (fun x ↦ a (diag c x) - diag c (b x)) p := rfl

/-- Eintrag zum Monom r nach dem Basiswechsel b. Die Spalte p bezeichnet
bei gleichen Indizes einen Funktionswert, sonst einen Polarwert. -/
def transformedMonomial (b : BasisChange d) (p r : Pair d) : F :=
  let u := b (unit p.val.1)
  let v := b (unit p.val.2)
  if p.val.1 = p.val.2 then u r.val.1 * u r.val.2
  else u r.val.1 * v r.val.2 + v r.val.1 * u r.val.2

private theorem columns_post (a : BasisChange k) (q : Vec d → Vec k) (p : Pair d) :
    columns (fun x ↦ a (q x)) p = a (columns q p) := by
  dsimp only [columns]
  split <;> simp only [pol, map_sub]

private theorem columns_pre (b : BasisChange d) (c : Pair d → Vec k) (p : Pair d) :
    columns (fun x ↦ diag c (b x)) p = ∑ r, transformedMonomial b p r • c r := by
  dsimp only [columns, transformedMonomial]
  split
  · next h => simp only [h, diag, bil]
  · next h =>
      have hp (x y : Vec d) :
          pol (fun t ↦ diag c (b t)) x y = bil c (b x) (b y) + bil c (b y) (b x) := by
        rw [← pol_diag]
        simp only [pol, map_add]
      simp only [hp, bil, add_smul, Finset.sum_add_distrib]

/-- Explizite Formel für jede Ausgabespalte des linearen Systems. -/
theorem constraintMap_column (b : BasisChange d) (a : BasisChange k)
    (c : Pair d → Vec k) (p : Pair d) :
    constraintMap b a c p = a (c p) - ∑ r, transformedMonomial b p r • c r := by
  change columnsLinear ((fun x ↦ a (diag c x)) - (fun x ↦ diag c (b x))) p = _
  rw [map_sub, Pi.sub_apply]
  change columns (fun x ↦ a (diag c x)) p - columns (fun x ↦ diag c (b x)) p = _
  rw [columns_post, columns_diag, columns_pre]

/-- Die Fixpunktgleichung wird in beiden Richtungen durch die Spalten
wiedergegeben. -/
theorem diag_constraintMap (b : BasisChange d) (a : BasisChange k)
    (c : Pair d → Vec k) (x : Vec d) :
    diag (constraintMap b a c) x = a (diag c x) - diag c (b x) := by
  let f := fun y ↦ a (diag c y)
  let g := fun y ↦ diag c (b y)
  have hc := diag_law c
  have hf : QuadLaw f := by
    refine ⟨by simp only [f, hc.1, map_zero], ?_⟩
    intro u v w
    simpa only [f, map_sub, map_add] using congrArg a (hc.2 u v w)
  have hg : QuadLaw g := by
    refine ⟨by simp only [g, map_zero, hc.1], ?_⟩
    intro u v w
    simp only [g, map_add]
    exact hc.2 (b u) (b v) (b w)
  have h : diagLinear (columnsLinear (f - g)) = f - g := by
    rw [map_sub, map_sub]
    exact congrArg₂ (· - ·) (reconstruct f hf.1 hf.2) (reconstruct g hg.1 hg.2)
  exact congrFun h x

theorem mem_ker_constraintMap_iff (b : BasisChange d) (a : BasisChange k)
    (c : Pair d → Vec k) :
    c ∈ LinearMap.ker (constraintMap b a) ↔ ∀ x, a (diag c x) = diag c (b x) := by
  rw [LinearMap.mem_ker, ← diag_injective.eq_iff]
  constructor
  · intro h x
    have hx := congrFun h x
    rw [diag_constraintMap] at hx
    apply sub_eq_zero.mp
    exact hx.trans (by simp [diag, bil])
  · intro h
    funext x
    rw [diag_constraintMap, h, sub_self]
    simp [diag, bil]

/-- Die Fixpunkte sind bijektiv zu den Lösungen des homogenen Systems. -/
noncomputable def fixedKerEquiv (b : BasisChange d) (a : BasisChange k) :
    {q : AllMaps d k // ∀ x, a (q.val x) = q.val (b x)} ≃
      LinearMap.ker (constraintMap b a) where
  toFun q := ⟨columns q.val.val, by
    rw [mem_ker_constraintMap_iff, reconstruct _ q.val.property.1 q.val.property.2]
    exact q.property⟩
  invFun c := ⟨⟨diag c.val, diag_law c.val⟩, (mem_ker_constraintMap_iff b a _).mp c.property⟩
  left_inv q := Subtype.ext (Subtype.ext (reconstruct _ q.val.property.1 q.val.property.2))
  right_inv c := Subtype.ext (columns_diag c.val)

/-- Jeder freie binäre Koeffizient verdoppelt die Zahl der Fixpunkte. -/
theorem fixed_eq_pow (b : BasisChange d) (a : BasisChange k) :
    fixed b a = 2 ^ Module.finrank F (LinearMap.ker (constraintMap b a)) := by
  rw [fixed, Nat.card_congr (fixedKerEquiv b a), Module.natCard_eq_pow_finrank (K := F),
    Nat.card_zmod]

end Gruppen2048.Binary
