module

public import Gruppen2048.PcFrameFixed
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Geschlossene Formel für die Summe der sechs Fixpunktzahlen. Dabei steht `f` für die
Anzahl der Fixvektoren von `T`, `p` für die von `T²` und `u` für die Größe des Kerns
von `T² + T + 1`. -/
def frameCount (f p u : ℕ) : ℕ :=
  (f - 1) * (f - 2) + 3 * (p - f) + 2 * (u - 1)

/-! ### Umorientierung als Abbildung auf Rahmen -/

/-- Die Umorientierung `i` als Selbstabbildung der Menge der Rahmen. -/
def conjFrame {d : ℕ} (i : Fin 6) (q : Frame d) : Frame d :=
  ⟨orient i q.val.1 q.val.2, orient_good i q⟩

/-- Ist `i` laut Tafel selbstinvers, so ist `conjFrame i` eine Involution. -/
theorem conjFrame_conjFrame {d : ℕ} (i : Fin 6) (hi : table i i = 0) (q : Frame d) :
    conjFrame i (conjFrame i q) = q := by
  have h1 : orient i (orient i q.val.1 q.val.2).1 (orient i q.val.1 q.val.2).2 =
      orient (table i i) q.val.1 q.val.2 :=
    orient_orient i i q.val.1 q.val.2
  have h2 : orient (table i i) q.val.1 q.val.2 = orient 0 q.val.1 q.val.2 := by
    rw [hi]
  have h3 : orient 0 q.val.1 q.val.2 = q.val := rfl
  exact Subtype.ext (h1.trans (h2.trans h3))

/-- Der Twist eines umorientierten Rahmens wird durch die Tafel beschrieben. -/
theorem twist_conjFrame {d : ℕ} (T : Vec d →ₗ[F] Vec d) (i j : Fin 6) (q : Frame d) :
    twist T j (conjFrame i q) = orient (table i j) (T q.val.1) (T q.val.2) := by
  have h := orient_map T i q.val.1 q.val.2
  have h1 : T (orient i q.val.1 q.val.2).1 = (orient i (T q.val.1) (T q.val.2)).1 :=
    (congrArg Prod.fst h).symm
  have h2 : T (orient i q.val.1 q.val.2).2 = (orient i (T q.val.1) (T q.val.2)).2 :=
    (congrArg Prod.snd h).symm
  change orient j (T (orient i q.val.1 q.val.2).1) (T (orient i q.val.1 q.val.2).2) =
    orient (table i j) (T q.val.1) (T q.val.2)
  rw [h1, h2]
  exact orient_orient i j (T q.val.1) (T q.val.2)

/-- Gilt in der Tafel `k · i = i · j`, so überführt `conjFrame i` die Fixrahmen zu `k`
in Fixrahmen zu `j`. -/
theorem conjFrame_fixed {d : ℕ} (T : Vec d →ₗ[F] Vec d) (i j k : Fin 6)
    (h : table k i = table i j) (q : Frame d) (hq : twist T k q = q.val) :
    twist T j (conjFrame i q) = (conjFrame i q).val :=
  calc
    twist T j (conjFrame i q) = orient (table i j) (T q.val.1) (T q.val.2) :=
      twist_conjFrame T i j q
    _ = orient (table k i) (T q.val.1) (T q.val.2) := by rw [h]
    _ = orient i (twist T k q).1 (twist T k q).2 :=
      (orient_orient k i (T q.val.1) (T q.val.2)).symm
    _ = orient i q.val.1 q.val.2 := by rw [hq]
    _ = (conjFrame i q).val := rfl

/-! ### Konjugierte Umorientierungen haben gleich viele Fixrahmen -/

/-- Bijektion zwischen den Fixrahmen zweier Umorientierungen `k` und `j`, die durch die
selbstinverse Umorientierung `i` konjugiert sind. -/
def conjFixedEquiv {d : ℕ} (T : Vec d →ₗ[F] Vec d) (i j k : Fin 6)
    (hi : table i i = 0) (h : table k i = table i j) (h' : table j i = table i k) :
    {q : Frame d // twist T k q = q.val} ≃ {q : Frame d // twist T j q = q.val} where
  toFun q := ⟨conjFrame i q.val, conjFrame_fixed T i j k h q.val q.property⟩
  invFun q := ⟨conjFrame i q.val, conjFrame_fixed T i k j h' q.val q.property⟩
  left_inv q := Subtype.ext (conjFrame_conjFrame i hi q.val)
  right_inv q := Subtype.ext (conjFrame_conjFrame i hi q.val)

/-- Konjugierte Umorientierungen besitzen gleich viele Fixrahmen. -/
theorem fixedFrames_conj {d : ℕ} (T : Vec d →ₗ[F] Vec d) (i j k : Fin 6)
    (hi : table i i = 0) (h : table k i = table i j) (h' : table j i = table i k) :
    fixedFrames T k = fixedFrames T j :=
  Nat.card_congr (conjFixedEquiv T i j k hi h h')

/-- Die Transposition `2` ist mittels `3` zur Vertauschung `1` konjugiert. -/
theorem fixedFrames_two {d : ℕ} (T : Vec d →ₗ[F] Vec d) :
    fixedFrames T 2 = fixedFrames T 1 :=
  fixedFrames_conj T 3 1 2 (by decide) (by decide) (by decide)

/-- Die Transposition `3` ist mittels `2` zur Vertauschung `1` konjugiert. -/
theorem fixedFrames_three {d : ℕ} (T : Vec d →ₗ[F] Vec d) :
    fixedFrames T 3 = fixedFrames T 1 :=
  fixedFrames_conj T 2 1 3 (by decide) (by decide) (by decide)

/-- Die beiden Dreizyklen `4` und `5` sind mittels der Vertauschung `1` konjugiert. -/
theorem fixedFrames_four {d : ℕ} (T : Vec d →ₗ[F] Vec d) :
    fixedFrames T 4 = fixedFrames T 5 :=
  fixedFrames_conj T 1 5 4 (by decide) (by decide) (by decide)

/-! ### Die Gesamtsumme -/

/-- Die Summe der Fixrahmenzahlen über alle sechs Umorientierungen. -/
theorem frameCount_eq {d : ℕ} (T : Vec d →ₗ[F] Vec d) :
    ∑ j : Fin 6, fixedFrames T j =
      frameCount (fixedVectors T) (fixedVectors (T.comp T)) (rotatingVectors T) := by
  -- Die Summe wird ausgeschrieben.
  have hs : ∑ j : Fin 6, fixedFrames T j =
      fixedFrames T 0 + fixedFrames T 1 + fixedFrames T 2 + fixedFrames T 3 +
        fixedFrames T 4 + fixedFrames T 5 :=
    Fin.sum_univ_six (fixedFrames T)
  -- Die drei Vertreter der Konjugationsklassen.
  have h0 : fixedFrames T 0 = (fixedVectors T - 1) * (fixedVectors T - 2) :=
    fixedFrames_zero T
  have h1 : fixedFrames T 1 = fixedVectors (T.comp T) - fixedVectors T := by
    have h : fixedFrames T 1 + fixedVectors T = fixedVectors (T.comp T) :=
      fixedFrames_swap T
    omega
  have h5 : fixedFrames T 5 = rotatingVectors T - 1 := by
    have h : fixedFrames T 5 + 1 = rotatingVectors T := fixedFrames_cycle T
    omega
  -- Einsetzen und Zusammenfassen gleicher Summanden.
  rw [hs, fixedFrames_two T, fixedFrames_three T, fixedFrames_four T, h0, h1, h5]
  unfold frameCount
  omega

end Gruppen2048.PC.Plane
