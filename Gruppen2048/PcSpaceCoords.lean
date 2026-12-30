module

public import Gruppen2048.PcSpaceSmall

/-!
# Koordinaten für den Fixpunktbeitrag

Eine lineare Abbildung ist durch ihre Werte auf den Einheitsvektoren
eindeutig bestimmt, und diese Werte sind frei wählbar. Damit wird der
Fixpunktbeitrag eines Paares von Basiswechseln zur Anzahl der Lösungen
eines expliziten Gleichungssystems für Spaltentupel.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Lineare Fortsetzung eines Tupels von Spalten. -/
noncomputable def ofColumns {d k : ℕ} (v : Fin k → Vec d) : Columns d k where
  toFun x := ∑ j, x j • v j
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply]

theorem ofColumns_apply {d k : ℕ} (v : Fin k → Vec d) (x : Vec k) :
    ofColumns v x = ∑ j, x j • v j := rfl

/-- Die Fortsetzung nimmt auf den Einheitsvektoren die vorgegebenen Werte an. -/
theorem ofColumns_unit {d k : ℕ} (v : Fin k → Vec d) (i : Fin k) :
    ofColumns v (unit i) = v i := by
  rw [ofColumns_apply]
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro j _ hj
    have h : (unit i : Vec k) j = 0 := by simp [unit, hj.symm]
    rw [h, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h
  · have h : (unit i : Vec k) i = 1 := by simp [unit]
    rw [h, one_smul]

/-- Jede lineare Abbildung ist die Linearkombination ihrer Spalten. -/
theorem columns_apply {d k : ℕ} (f : Columns d k) (x : Vec k) :
    f x = ∑ j, x j • f (unit j) := by
  calc
    f x = f (∑ j, x j • unit j) := congrArg (fun y => f y) (vec_units x).symm
    _ = ∑ j, f (x j • unit j) := map_sum f _ _
    _ = ∑ j, x j • f (unit j) :=
      Finset.sum_congr rfl fun j _ => map_smul f (x j) (unit j)

/-- Lineare Abbildungen entsprechen den Tupeln ihrer Werte auf den Einheitsvektoren. -/
noncomputable def coordEquiv (d k : ℕ) : Columns d k ≃ (Fin k → Vec d) where
  toFun f i := f (unit i)
  invFun v := ofColumns v
  left_inv f := by
    apply LinearMap.ext
    intro x
    exact (columns_apply f x).symm
  right_inv v := by
    funext i
    exact ofColumns_unit v i

theorem coordEquiv_apply {d k : ℕ} (f : Columns d k) (i : Fin k) :
    coordEquiv d k f i = f (unit i) := rfl

theorem coordEquiv_symm_apply {d k : ℕ} (v : Fin k → Vec d) (x : Vec k) :
    (coordEquiv d k).symm v x = ∑ j, x j • v j := rfl

/-- Gleichheit linearer Abbildungen genügt es auf den Einheitsvektoren zu prüfen. -/
theorem columns_ext {d k : ℕ} {f h : Columns d k}
    (e : ∀ i, f (unit i) = h (unit i)) : f = h :=
  (coordEquiv d k).injective (funext e)

/-- Der Kern des Differenzoperators, beschrieben durch Gleichungen für die Spalten. -/
theorem mem_difference_ker_iff {d k : ℕ} (g : BasisChange d) (b : BasisChange k)
    (f : Columns d k) :
    f ∈ (difference g b).ker ↔
      ∀ i, g (f (unit i)) = ∑ j, (b (unit i)) j • f (unit j) := by
  rw [LinearMap.mem_ker]
  change g.toLinearMap.comp f - f.comp b.toLinearMap = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h i
    have e := LinearMap.congr_fun h (unit i)
    change g (f (unit i)) = f (b (unit i)) at e
    exact e.trans (columns_apply f (b (unit i)))
  · intro h
    apply columns_ext
    intro i
    change g (f (unit i)) = f (b (unit i))
    exact (h i).trans (columns_apply f (b (unit i))).symm

/-- Der Beitrag ist die Mächtigkeit des Kerns des Differenzoperators. -/
theorem contribution_card {d k : ℕ} (g : BasisChange d) (b : BasisChange k) :
    contribution g b = Nat.card (difference g b).ker := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
  rfl

/-- Der Kern des Differenzoperators als Lösungsmenge in Koordinaten. -/
noncomputable def kerCoordEquiv {d k : ℕ} (g : BasisChange d) (b : BasisChange k) :
    (difference g b).ker ≃
      {v : Fin k → Vec d // ∀ i, g (v i) = ∑ j, (b (unit i)) j • v j} :=
  (coordEquiv d k).subtypeEquiv fun f => mem_difference_ker_iff g b f

/-- Der Beitrag zählt die Spaltentupel, die das Gleichungssystem erfüllen. -/
theorem contribution_coords {d k : ℕ} (g : BasisChange d) (b : BasisChange k) :
    contribution g b =
      Nat.card {v : Fin k → Vec d // ∀ i, g (v i) = ∑ j, (b (unit i)) j • v j} :=
  (contribution_card g b).trans (Nat.card_congr (kerCoordEquiv g b))

end Gruppen2048.Binary.Space
