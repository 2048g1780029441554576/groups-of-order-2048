module

public import Gruppen2048.QuarticFlatJointGenerate

/-! The cubic and square blocks for a single free coefficient. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {d m k b r : ℕ} {ps : Places} {ts : List Test}
    {g : BasisChange d} {C : Covec d} {X : Floor d r} {K : BasisChange k} {M : Marks d k}
    {t : Term k}

noncomputable abbrev basisCol (hp : GoodPlaces d m ps) (p : Fin m) :=
  (coeffCodec hp).symm (unit p)

theorem basis_unpack (hp : GoodPlaces d m ps) (p : Fin m) :
    unpack m (2^p.val) = coeffCodec hp (basisCol hp p) := by
  rw [basisCol,LinearEquiv.apply_symm_apply,deltaWords_unpack_pow]

theorem basis_test (hp : GoodPlaces d m ps) (p : Fin m) (ts : List Test)
    {w : ℕ} {u : Third.Target d} (h : unpack (d+1) w = targetMap d u) :
    unpack ts.length (testCol d ps ts w p.val) =
      readLaw d ts (lawMap d (fixedCol u (basisCol hp p))) := by
  apply bitLaw_ok hp ts p h
  intro t
  change toField (basisCol hp p t) • u = _
  rw [basisCol,← shiftBasis_eq]
  split
  next he => rw [he,shiftBasis_self,toField_from,one_smul]
  next he => rw [shiftBasis_ne _ _ he,map_zero,zero_smul]

theorem mark_spoke (M : Marks d k) (j : Fin k) (q : Coeffs d) :
    markArray M (spoke j q) = fixedCol (M (unit j)) q := by
  rw [markArray,LinearMap.sum_apply,Fintype.sum_eq_single j]
  · change fixedCol _ ((unit j : Vec k) j • q) = _
    simp [unit]
  intro i hi
  change fixedCol _ ((unit i : Vec k) j • q) = _
  simp [unit,hi]

theorem spoke_delta (g : BasisChange d) (K : BasisChange k) (j i : Fin k) (q : Coeffs d) :
    defect g K (spoke j q) (unit i) = (Code.dual K (unit i)) j • q +
      (if j = i then changeCoeffs g 1 q else 0) := by
  rw [defect_apply,deltaWords_sub_eq_add,add_comm]
  change _ + changeCoeffs g 1 ((unit i : Vec k) j • q) = _
  by_cases he : j = i
  · simp [he,unit,spoke]
  simp [he,unit,Ne.symm he,spoke]

theorem spoke_eval (hp : GoodPlaces d m ps) (j : Fin k) (p : Fin m) (x : ℕ) :
    unpack m (if x.testBit j.val then 2^p.val else 0) =
      coeffCodec hp (spoke j (basisCol hp p) (unpack k x)) := by
  change _ = coeffCodec hp ((if x.testBit j.val then (1 : F) else 0) • _)
  split
  · rw [one_smul,basis_unpack]
  rw [zero_smul,map_zero,unpack_zero]

theorem spoke_lift (hp : GoodPlaces d m ps) (j : Fin k) (p : Fin m)
    {w f : ℕ} (h : unpack (d+1) w = targetMap d (M (unit j)))
    (hf : coeffCodec hp (changeCoeffs g 1 (basisCol hp p)) = unpack m f) :
    unpack m (if w.testBit d then f ^^^ 2^p.val else 0) =
      coeffCodec hp (Incidence.shift g (spoke j (basisCol hp p) (squareVec M))) := by
  have he : squareVec M j = scalarBit (w.testBit d) := (high_bit h).symm
  change _ = coeffCodec hp (Incidence.shift g (squareVec M j • basisCol hp p))
  rw [he,scalarBit]
  split
  · rw [one_smul,shift_eq,deltaWords_sub_eq_add,map_add,hf,unpack_xor,basis_unpack]
  rw [zero_smul,map_zero,map_zero,unpack_zero]

end Gruppen2048.Binary.Fourth.Flat.Joint
