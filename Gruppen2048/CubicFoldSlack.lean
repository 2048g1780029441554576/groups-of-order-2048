module

public import Gruppen2048.CubicFoldFrame
public import Gruppen2048.CubicFoldSub
public import Gruppen2048.CubicPlaneProduct

/-! Die Bedingungen eines Trägers werden an seinen Erzeugern und
den Koordinatenformen getestet. Die resultierenden Spalten dienen
als zusätzlicher Spielraum in der gemeinsamen Matrix. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d m : ℕ} {ps : Places} {P : First d} {gs fs : List ℕ}

theorem coord_full (d : ℕ) :
    Submodule.span F (Set.range (coordForm (d := d))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro b
  rw [pureCovec_sum b]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

def restrictWord (d : ℕ) (ps : Places) (u j : ℕ) : ℕ :=
  if u.testBit d then lineWord ps (u % 2^d) (2^j)
  else productWord ps (u % 2^d) (2^j)

theorem restrictWord_eq (hp : GoodPlaces d m ps) {u : ℕ} {t : Target d}
    (hu : unpack (d+1) u = targetMap d t) (j : Fin d) :
    unpack m (restrictWord d ps u j.val) =
      coeffCodec hp (productCol t.1 (coordForm j) - t.2 • productCol (coordForm j) (coordForm j)) := by
  have hh := target_high hu
  rw [restrictWord,target_low hu,← covec_coord]
  cases h : u.testBit d
  · rw [h] at hh
    change (0 : F) = t.2 at hh
    rw [← hh,zero_smul,sub_zero]
    exact productWord_eq hp _ _
  · rw [h] at hh
    change (1 : F) = t.2 at hh
    rw [← hh,one_smul,deltaWords_sub_eq_add,add_comm]
    exact lineWord_eq hp _ _

def restrictGrid (d : ℕ) (ps : Places) (xs : List ℕ) : List ℕ :=
  grid xs.length d fun i j => restrictWord d ps xs[i]! j

theorem restrictGrid_vectors (hp : GoodPlaces d m ps) (xs : List ℕ) :
    vectors (coeffCodec hp) (restrictGrid d ps xs) =
      {w : Coeffs d | ∃ (i : Fin xs.length) (j : Fin d),
        productCol (basisAt d xs i).1 (coordForm j) -
          (basisAt d xs i).2 • productCol (coordForm j) (coordForm j) = w} := by
  ext w
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨i,j,rfl⟩ := (grid_mem _ _ _ _).mp hx
    exact ⟨i,j,(coeffCodec hp).injective
      ((restrictWord_eq hp (basisAt_unpack d xs i) j).symm.trans he.symm)⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨_,(grid_mem _ _ _ _).mpr ⟨i,j,rfl⟩,(restrictWord_eq hp (basisAt_unpack d xs i) j).symm⟩

def slackList (d m : ℕ) (ps : Places) (fs xs : List ℕ) :=
  deltaWords m fs ++ restrictGrid d ps xs

theorem slackList_bound (hp : GoodPlaces d m ps)
    (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs) (xs : List ℕ) :
    ∀ w ∈ slackList d m ps fs xs, w < 2^m := by
  intro w hw
  rcases List.mem_append.mp hw with hh | hh
  · exact deltaWords_bound hf _ hh
  obtain ⟨i,j,rfl⟩ := (grid_mem _ _ _ _).mp hh
  unfold restrictWord
  split
  · apply lineWord_bound hp
  · apply productWord_bound hp

theorem slackList_span (hp : GoodPlaces d m ps)
    (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs) (xs : List ℕ) :
    Plane.planeRestrictions P (carrier d xs) =
      Submodule.span F (vectors (coeffCodec hp) (slackList d m ps fs xs)) := by
  rw [carrier_range,planeRestrictions_span_family P _ _ (coord_full d),slackList,
    vectors_append,Submodule.span_union,deltaWords_span hf,restrictGrid_vectors]

def countBelow (d m k : ℕ) (ps : Places) (ts : List Test) (gs us xs : List ℕ) :=
  let fs := coeffWords ps gs
  evalBelow d m us.length k ps ts gs fs us (slackList d m ps fs xs)

theorem countBelow_eq {ts : List Test} (hp : GoodPlaces d m ps) (ht : Covers d ts)
    (hg : DualColumns P gs) (us xs : List ℕ)
    (hr : boundedRank (d+1) us = us.length)
    (hs : boundedRank (d+1) (us ++ xs) = boundedRank (d+1) xs)
    {k : ℕ} (h5 : k ≤ 5) :
    countBelow d m k ps ts gs us xs = below P (carrier d us) (carrier d xs) k := by
  obtain ⟨B,hb⟩ := carrier_basis d us hr
  have hf := coeffWords_ok hp hg
  exact evalBelow_eq hp ht hg hf B hb (slackList_bound hp hf xs) (slackList_span hp hf xs)
    ((carrier_le_iff d us xs).2 hs) h5

end Gruppen2048.Binary.Third.Pairing.Fold
