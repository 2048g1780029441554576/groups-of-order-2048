module

public import Gruppen2048.CubicFoldTarget
public import Gruppen2048.CubicFoldCat
public import Gruppen2048.CubicDualCheck

/-!
# Transport gepackter Zielvektoren

Ein Zielvektor besteht aus den d Koordinaten einer Linearform und einem
zusätzlichen Skalarbit. Ein Basiswechsel wirkt auf die unteren d Bits über
die dualen Spalten und lässt das oberste Bit unverändert. Außerdem wird
gezeigt, dass die Kodierung der Zielvektoren bijektiv ist.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

/-- Gepackte Wirkung: duale Spalten auf den unteren d Bits, Identität darüber. -/
def actTarget (d : ℕ) (gs : List ℕ) (x : ℕ) : ℕ :=
  catBits d (applyBits gs (x % 2^d)) (x >>> d)

/-- Unterhalb von d stehen die Bits des transformierten unteren Teils. -/
theorem actTarget_bit_low (d : ℕ) (gs : List ℕ) (x : ℕ) (i : Fin d) :
    (actTarget d gs x).testBit i.val =
      (applyBits gs (x % 2^d)).testBit i.val := by
  unfold actTarget
  exact catBits_low _ _ i.isLt

/-- Das Bit an der Stelle d bleibt unverändert. -/
theorem actTarget_bit_high (d : ℕ) (gs : List ℕ) (x : ℕ) :
    (actTarget d gs x).testBit d = x.testBit d := by
  have h0 := catBits_high d (applyBits gs (x % 2^d)) (x >>> d) 0
  rw [Nat.testBit_shiftRight] at h0
  exact h0

/-- Die unteren d Bits sind die Kennzahl der Linearform. -/
theorem target_low {d : ℕ} {u : Target d} {x : ℕ}
    (h : unpack (d+1) x = targetMap d u) : x % 2^d = covecCode u.1 := by
  apply unpack_inj (k := d) (Nat.mod_lt _ (Nat.two_pow_pos d)) (covec_bound _)
  funext i
  have h1 : unpack d (x % 2^d) i = unpack (d+1) x i.castSucc := by
    change (if (x % 2^d).testBit i.val then (1 : F) else 0) =
      if x.testBit i.val then (1 : F) else 0
    rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
  exact h1.trans ((congrFun h i.castSucc).trans
    ((targetMap_lo u i).trans (covec_unpack u.1 i).symm))

/-- Das Bit an der Stelle d ist der skalare Anteil. -/
theorem target_high {d : ℕ} {u : Target d} {x : ℕ}
    (h : unpack (d+1) x = targetMap d u) :
    (if x.testBit d then (1 : F) else 0) = u.2 := by
  have h1 : unpack (d+1) x (Fin.last d) = u.2 :=
    (congrFun h (Fin.last d)).trans (targetMap_hi u)
  exact h1

/-- Die gepackte Wirkung berechnet den Rückzug des Zielvektors. -/
theorem actTarget_ok {d : ℕ} {P : First d} {gs : List ℕ}
    (hg : DualColumns P gs) {x : ℕ} {u : Target d}
    (h : unpack (d+1) x = targetMap d u) :
    unpack (d+1) (actTarget d gs x) = targetMap d (pullPair P u) := by
  funext p
  refine Fin.lastCases ?_ (fun i => ?_) p
  · -- Das oberste Bit trägt den unveränderten skalaren Anteil.
    have h1 : unpack (d+1) (actTarget d gs x) (Fin.last d) = u.2 := by
      change (if (actTarget d gs x).testBit d then (1 : F) else 0) = u.2
      rw [actTarget_bit_high]
      exact target_high h
    have h2 : targetMap d (pullPair P u) (Fin.last d) = u.2 :=
      targetMap_hi (pullPair P u)
    exact h1.trans h2.symm
  · -- Die unteren Bits werden durch die dualen Spalten zurückgezogen.
    have h1 : unpack (d+1) (actTarget d gs x) i.castSucc =
        unpack d (applyBits gs (x % 2^d)) i := by
      change (if (actTarget d gs x).testBit i.val then (1 : F) else 0) =
        if (applyBits gs (x % 2^d)).testBit i.val then (1 : F) else 0
      rw [actTarget_bit_low]
    have h2 : applyBits gs (x % 2^d) = covecCode (pullForm P u.1) :=
      (congrArg (applyBits gs) (target_low h)).trans (DualColumns.apply hg u.1)
    have h3 : unpack d (applyBits gs (x % 2^d)) i =
        unpack d (covecCode (pullForm P u.1)) i :=
      congrArg (fun n : ℕ => unpack d n i) h2
    have h4 : targetMap d (pullPair P u) i.castSucc =
        pullForm P u.1 (unit i) := targetMap_lo (pullPair P u) i
    exact h1.trans (h3.trans ((covec_unpack (pullForm P u.1) i).trans h4.symm))

/-- Die Linearform mit vorgegebenen Koeffizienten. -/
noncomputable def transportForm {d : ℕ} (c : Vec d) : Vec d →ₗ[F] F where
  toFun x := ∑ i : Fin d, x i * c i
  map_add' x y := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      Finset.mul_sum]

/-- Der Testvektor mit genau einer Eins an der Stelle j. -/
def transportUnit {d : ℕ} (j : Fin d) : Vec d :=
  fun i => if i = j then (1 : F) else 0

/-- Auf den Testvektoren nimmt die Form ihre Koeffizienten an. -/
theorem transportForm_unit {d : ℕ} (c : Vec d) (j : Fin d) :
    transportForm c (transportUnit j) = c j := by
  change (∑ i : Fin d, (if i = j then (1 : F) else 0) * c i) = c j
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl, one_mul]
  · intro i _ hi
    rw [ite_eq_right hi, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Aus d+1 Koordinaten entstehen eine Linearform und ein Skalar. -/
noncomputable def transportLift {d : ℕ} (v : Vec (d+1)) : Target d :=
  (transportForm (fun i : Fin d => v i.castSucc), v (Fin.last d))

/-- Verschiedene Koordinatenvektoren liefern verschiedene Zielpaare. -/
theorem transportLift_injective (d : ℕ) :
    Function.Injective (transportLift (d := d)) := by
  intro v w h
  have h1 : transportForm (fun i : Fin d => v i.castSucc) =
      transportForm (fun i : Fin d => w i.castSucc) :=
    congrArg (fun t : Target d => t.1) h
  have h2 : v (Fin.last d) = w (Fin.last d) :=
    congrArg (fun t : Target d => t.2) h
  funext p
  refine Fin.lastCases ?_ (fun j => ?_) p
  · exact h2
  · have e : transportForm (fun i : Fin d => v i.castSucc) (transportUnit j) =
        transportForm (fun i : Fin d => w i.castSucc) (transportUnit j) :=
      congrArg (fun l : Vec d →ₗ[F] F => l (transportUnit j)) h1
    exact (transportForm_unit (fun i : Fin d => v i.castSucc) j).symm.trans
      (e.trans (transportForm_unit (fun i : Fin d => w i.castSucc) j))

/-- Die Kodierung der Zielvektoren ist bijektiv. Die Verkettung mit
`transportLift` ist eine injektive Selbstabbildung einer endlichen Menge
und daher surjektiv. -/
theorem targetMap_bijective (d : ℕ) : Function.Bijective (targetMap d) := by
  refine ⟨targetMap_injective d, ?_⟩
  haveI hfin : Finite (Vec (d+1)) := by
    change Finite (Fin (d+1) → ZMod 2)
    infer_instance
  have hi : Function.Injective
      (fun v : Vec (d+1) => targetMap d (transportLift v)) := by
    intro a b hab
    exact transportLift_injective d (targetMap_injective d hab)
  intro v
  obtain ⟨w, hw⟩ := Finite.injective_iff_surjective.mp hi v
  exact ⟨transportLift w, hw⟩

/-- Jede Zahl kodiert mit ihren unteren d+1 Bits einen Zielvektor. -/
theorem target_exists (d x : ℕ) :
    ∃ u : Target d, unpack (d+1) x = targetMap d u := by
  obtain ⟨u, hu⟩ := (targetMap_bijective d).2 (unpack (d+1) x)
  exact ⟨u, hu.symm⟩

end Gruppen2048.Binary.Third.Pairing.Fold
