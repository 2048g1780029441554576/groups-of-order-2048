module

public import Gruppen2048.PcSpaceFreeThree
public import Gruppen2048.PcSpaceJointCount

/-! Die Fixpunktsumme für zulässige Dreierschichten lässt sich vollständig
durch Ränge binärer Matrizen auswerten. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

open Gruppen2048.PC.Plane

variable {e k n : ℕ} {m : List ℕ} {g : BasisChange (e+k)}

private theorem char_two {d : ℕ} (x y : Vec d) : x = y ↔ y + x = 0 := by
  have ha : x + x = 0 := funext fun i => (by decide : ∀ a : F, a + a = 0) (x i)
  exact ⟨fun h => h ▸ ha, fun h => add_right_cancel (ha.trans h.symm)⟩

theorem badSeven (h : Encodes g m) :
    singles (fun x => g (g (g x)) = x + g x + g (g x) ∧ x + g (g x) ∈ (topPart e k).ker) =
      jointPower e k m [true,true,true] [true,false] := by
  rw [← jointPower_eq h]
  apply freePair_singles_congr
  intro x
  rw [char_two (g (g (g x))) (x + g x + g (g x))]
  simp [coefficients, probeFun, map_add, add_assoc]

theorem badThree (h : Encodes g m) :
    singles (fun x => g (g (g x)) = x + g x ∧ x ∈ (topPart e k).ker) =
      jointPower e k m [true,true,false] [] := by
  rw [← jointPower_eq h]
  apply freePair_singles_congr
  intro x
  rw [char_two (g (g (g x))) (x + g x)]
  simp [coefficients, probeFun, map_add, add_assoc]

theorem badFive (h : Encodes g m) :
    singles (fun x => g (g (g x)) = x + g (g x) ∧ x ∈ (topPart e k).ker) =
      jointPower e k m [true,false,true] [] := by
  rw [← jointPower_eq h]
  apply freePair_singles_congr
  intro x
  rw [char_two (g (g (g x))) (x + g (g x))]
  simp [coefficients, probeFun, map_add, add_assoc]

def tripleValue (e k : ℕ) (m : List ℕ) :=
  let a := powerCount (e+k) m [true]
  let b := jointPower e k m [true] []
  let c := powerCount (e+k) m [true,true] - jointPower e k m [true,true] []
  let s := powerCount (e+k) m [true,false] - jointPower e k m [true,false] [true]
  let u := powerCount (e+k) m [true,true,true] - jointPower e k m [true,true,true] [true,false]
  let v := powerCount (e+k) m [true,true,false] - jointPower e k m [true,true,false] []
  let w := powerCount (e+k) m [true,false,true] - jointPower e k m [true,false,true] []
  (a-b) * (a-2*b) * (a-4*b) + (56 * ((a-b) * c) +
    (21 * (s * (a-2*b)) + (42 * u + (24 * v + 24 * w))))

theorem tripleValue_eq (h : Encodes g m)
    (hp : ∀ x : Vec (e+k), x ∈ (topPart e k).ker ↔ g x ∈ (topPart e k).ker) :
    freeInner (topPart e k).ker g 3 = tripleValue e k m := by
  rw [freeInner_three _ g hp]
  simp only [tripleValue, badFixed h, badCycle h, badSwap h, badSeven h, badThree h, badFive h,
    solutions_eq_power h]

theorem RightTable.count_triples {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}
    (h : RightTable (e+k) n ms gens route) (hs : ms.all (topStable e) = true) :
    number (quotientAction e k n ms) (freePredicate (topPart e k).ker 3) =
      (ms.map (tripleValue e k)).sum / (n * 168) :=
  h.count_by_values hs 3 _ (fun _ _ he hp => tripleValue_eq he hp)

end Gruppen2048.Binary.Space
