module

public import Gruppen2048.CubicDualCheck
public import Gruppen2048.CubicDeltaWords
public import Gruppen2048.CubicProductWord
public import Gruppen2048.CubicEvalTotal
public import Gruppen2048.CubicValidPair

/-! Die Wirkung auf quadratischen Formen ist das Produkt der dualen
Spalten in den vorgegebenen Monompositionen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {d m : ℕ} {P : First d}
  {ps : Places} {gs : List ℕ}

theorem coeffWords_ok (hp : GoodPlaces d m ps) (hg : DualColumns P gs) :
    Represents (coeffCodec hp) (changeCoeffs P 1) (coeffWords ps gs) := by
  refine ⟨by rw [coeffWords,List.length_map,hp.1],?_,?_⟩
  · intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact productWord_bound hp _ _
  · intro p
    have hi : p.val < ps.length := hp.1.symm ▸ p.isLt
    rw [coeffCodec_unit,coeffWords,map_bang _ hi,places_get hp p]
    let i := (placesEquiv hp p).val.1
    let j := (placesEquiv hp p).val.2
    change coeffCodec hp (changeColumns P 1 (productCol (coordForm i) (coordForm j))) =
      unpack m (productWord ps gs[i.val]! gs[j.val]!)
    rw [hg.2.2 i,hg.2.2 j,productWord_eq hp,change_productCol]

theorem vectors_append (C : V ≃ₗ[F] Vec m) (xs ys : List ℕ) :
    vectors C (xs ++ ys) = vectors C xs ∪ vectors C ys := by
  ext v
  change (∃ x ∈ xs ++ ys, C v = unpack m x) ↔
    (∃ x ∈ xs, C v = unpack m x) ∨ ∃ x ∈ ys, C v = unpack m x
  simp only [List.mem_append,or_and_right,exists_or]

def lineTotal (d m k : ℕ) (ps : Places) (gs : List ℕ) (l b : ℕ) : ℕ :=
  let fs := coeffWords ps gs
  evalTotal m k fs [lineWord ps l b] (deltaWords m fs ++ supportWords d ps l)

def lineCell (d m k : ℕ) (ps : Places) (gs : List ℕ) (l b : ℕ) : ℕ :=
  lineTotal d m (k+1) ps gs l b - lineTotal d m k ps gs l b

end Gruppen2048.Binary.Third.Pairing
