module

public import Gruppen2048.CubicFoldBitLaw
public import Gruppen2048.CubicFoldKron
public import Gruppen2048.CubicFoldTransport
public import Gruppen2048.CubicFoldUnits

/-! Die beiden Teile einer Spalte des Gleichungssystems im selben Bitwort.
Der obere Teil speichert die Abweichung von der Fixpunktbedingung. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d m i : ℕ} {ps : Places} {ts : List Test} {P : First d}
    {gs fs : List ℕ} {L : Submodule F (Target d)}

def fixedWord (d m : ℕ) (fs : List ℕ) (p u v : ℕ) :=
  kron m (d+1) fs[p]! v ^^^ ((u % 2^(d+1)) <<< (p*(d+1)))

theorem fixedWord_ok (hp : GoodPlaces d m ps) (p : Fin m)
    (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs)
    {b : Target d} {u v : ℕ} (hu : unpack (d+1) u = targetMap d b)
    (hv : unpack (d+1) v = targetMap d (pullPair P b))
    (a : ArrayQ d) (ha : ∀ t, a t = if t = placesEquiv hp p then b else 0) :
    unpack (m*(d+1)) (fixedWord d m fs p.val u v) =
      arrayPack hp (fixedMap P a) := by
  funext n
  obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective n
  rw [fixedWord,unpack_xor,Pi.add_apply,unpack_kron,
    shift_block (Nat.mod_lt _ (Nat.two_pow_pos _)) p j l,mod_unpacked,hu,hv,
    arrayPack_apply,fixedMap_apply,deltaWords_sub_eq_add,Pi.add_apply,
    shifted_single hp P hf p b a ha,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ha]
  by_cases hj : p = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right hj,ite_eq_right (fun h => hj ((placesEquiv hp).injective h.symm)),map_zero]
    rfl

noncomputable def checkPack (hp : GoodPlaces d m ps) (ts : List Test) :=
  catMap (readLaw d ts) (arrayPack hp)

theorem checkPack_injective (hp : GoodPlaces d m ps) (ht : Covers d ts) :
    Function.Injective (checkPack hp ts) :=
  catMap_injective _ _ (readLaw_injective ht) (arrayPack_injective hp)

def checkCol (d m : ℕ) (ps : Places) (ts : List Test) (fs : List ℕ) (p u v : ℕ) :=
  catBits ts.length (pack (bitLaw d ps[p]! u) ts) (fixedWord d m fs p u v)

theorem checkCol_ok (hp : GoodPlaces d m ps) (ts : List Test)
    (hg : DualColumns P gs) (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs)
    (B : Vec i ≃ₗ[F] L) (j : Fin i) (p : Fin m) {u : ℕ}
    (hu : unpack (d+1) u = targetMap d (B (unit j)).val) :
    unpack (ts.length + m*(d+1)) (checkCol d m ps ts fs p.val u (actTarget d gs u)) =
      checkPack hp ts (constraints P B (paramCol hp j p)) := by
  let a := arrayOf B (paramCol hp j p)
  have ha := paramCol_array hp B j p
  exact unpack_cat _ _ (bitLaw_ok hp ts p hu a ha)
    (fixedWord_ok hp p hf hu (actTarget_ok hg hu) a ha)

end Gruppen2048.Binary.Third.Pairing.Fold
