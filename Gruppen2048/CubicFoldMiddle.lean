module

public import Gruppen2048.CubicFoldUnits
public import Gruppen2048.CubicFoldGenerators
public import Gruppen2048.CubicFoldCat
public import Gruppen2048.CubicFoldKron

/-!
# Kodierte Spalten des mittleren Anteils

Zu einer Koordinate `j` und einem Platz `p` wird das Bild der elementaren
Parameterspalte `paramCol hp j p` unter `middleMap` als gepacktes Wort
angegeben. Der erste Teil des Wortes ist das um eins verschobene und
gespreizte Wort `u`, das anschließend um `p` Stellen verschoben wird; der
zweite Teil ist das Wort `v` der Nebenbedingung.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d m i k n : ℕ} {ps : Places} {L : Submodule F (Target d)}
  {E : Type} [AddCommGroup E] [Module F E]

/-- Der Einheitsvektor zum Platz `p` hat am Platz `z` genau dann eine Eins,
wenn `p = z` gilt. -/
theorem middle_unit_apply (p z : Fin m) :
    (unit p : Vec m) z = if p = z then 1 else 0 := by
  by_cases h : p = z
  · subst h
    rw [ite_eq_left rfl]
    simp [unit]
  · rw [ite_eq_right h]
    simp [unit, h]

/-- Das um eins verschobene und gespreizte Wort trägt seine Einträge genau
an den Blockanfängen: In Block null steht eine Null, in Block `l+1` das
Bit `l` von `u`. -/
theorem middle_spread_unpack (u : ℕ) (w : Vec (k+1))
    (hw0 : w 0 = 0) (hws : ∀ l : Fin k, w l.succ = unpack k u l)
    (j : Fin (k+1)) (z : Fin m) :
    unpack ((k+1)*m) (spread m (k+1) (u <<< 1)) (finProdFinEquiv (j,z)) =
      if z.val = 0 then w j else 0 := by
  have hv : (finProdFinEquiv (j,z)).val = z.val + m*j.val :=
    finProdFinEquiv_apply_val _
  change (if (spread m (k+1) (u <<< 1)).testBit (finProdFinEquiv (j,z)).val
      then (1 : F) else 0) = _
  rw [hv, spread_bit (m := m) (k := k+1) (u <<< 1) j.val z.val j.isLt z.isLt,
    Nat.testBit_shiftLeft]
  by_cases hz : z.val = 0
  · rw [decide_eq_true hz, Bool.true_and, ite_eq_left hz]
    cases j using Fin.cases with
    | zero =>
      rw [hw0]
      simp
    | succ l =>
      rw [hws l, Fin.val_succ, decide_eq_true (show l.val + 1 ≥ 1 by omega),
        Bool.true_and, Nat.add_sub_cancel]
      rfl
  · rw [decide_eq_false hz, Bool.false_and, ite_eq_right hz]
    rfl

/-- Das gepackte Wort stellt das Bild der elementaren Parameterspalte unter
dem mittleren Anteil dar: Der erste Teil kodiert die Blöcke der
abgeflachten Zeilenwirkung, der zweite die Nebenbedingung. -/
theorem middle_word (hp : GoodPlaces d m ps) (B : Vec i ≃ₗ[F] L)
    (a : Vec k →ₗ[F] Source L) (C : Params d i →ₗ[F] E) (e : E →ₗ[F] Vec n)
    (j : Fin i) (p : Fin m) {u v : ℕ}
    (hu : ∀ l : Fin k, unpack k u l = sample B (a (unit l)) j)
    (hv : unpack n v = e (C (paramCol hp j p))) :
    unpack ((k+1)*m+n)
        (catBits ((k+1)*m) (spread m (k+1) (u <<< 1) <<< p.val) v) =
      catMap (flatten (coeffCodec hp) k) e
        (middleMap (rowAction B) a C (paramCol hp j p)) := by
  -- Die Bits des gespreizten Wortes an den Blockanfängen
  have key := middle_spread_unpack (k := k) (m := m) u
    (Fin.cons (0 : F) (fun l : Fin k => sample B (a (unit l)) j))
    (by simp) (fun l => by simp [hu l])
  -- Der erste Teil des Wortes kodiert die abgeflachten Blöcke
  have h1 : unpack ((k+1)*m) (spread m (k+1) (u <<< 1) <<< p.val) =
      flatten (coeffCodec hp) k
        (((rowAction B (paramCol hp j p)).comp a, 0, 0)) := by
    funext q
    obtain ⟨⟨j', z⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [flatten_apply, shift_spread (k := k+1) (m := m) _ key p j' z]
    cases j' using Fin.cases with
    | zero =>
      simp [rowAt]
    | succ l =>
      simp only [rowAt, Fin.cases_succ, Fin.cons_succ, LinearMap.comp_apply]
      rw [paramCol_row hp B j p (a (unit l)), map_smul,
        LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul,
        middle_unit_apply]
      by_cases hpz : p = z <;> simp [hpz]
  -- Zusammensetzen beider Teile
  have h2 := unpack_cat (flatten (coeffCodec hp) k) e h1 hv
  exact h2

end Gruppen2048.Binary.Third.Pairing.Fold
