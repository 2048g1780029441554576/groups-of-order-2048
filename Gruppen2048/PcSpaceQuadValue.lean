module

public import Gruppen2048.PcSpaceTripleValue
public import Gruppen2048.PcSpaceFreeQuadTerms
public import Gruppen2048.PcSpaceFreeQuadId
public import Gruppen2048.PcSpaceFreeQuadSplit
public import Gruppen2048.PcSpaceFreeQuadOneThree
public import Gruppen2048.PcSpaceFreeQuadSwap
public import Gruppen2048.PcSpaceFreeQuadDouble
public import Gruppen2048.PcSpaceFreeQuadSeven
public import Gruppen2048.PcSpaceFreeQuadCyclic
public import Gruppen2048.PcSpaceFreeQuadCycle

/-!
Vierdimensionale Unterräume, die einen vorgeschriebenen Unterraum nur in
null treffen. Für die Gleichung eines zyklischen Blocks prüfen wir zugleich
die verbotenen Spaltensummen über den Rang der gestapelten Matrix.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

open Gruppen2048.PC.Plane

variable {e k n : ℕ} {m : List ℕ} {g : BasisChange (e+k)}

private theorem char_two {d : ℕ} (x y : Vec d) : x = y ↔ y + x = 0 := by
  have ha : x + x = 0 := funext fun i => (by decide : ∀ a : F, a + a = 0) (x i)
  exact ⟨fun h => h ▸ ha, fun h => add_right_cancel (ha.trans h.symm)⟩

theorem badQuad1 (h : Encodes g m) :
    singles (fun x => g (g (g (g x))) = x ∧
      x + g x + g (g x) + g (g (g x)) ∈ (topPart e k).ker) = jointPower e k m [true,false,false,false] [true,true,true] := by
  rw [← jointPower_eq h]
  apply freePair_singles_congr
  intro x
  rw [char_two (g (g (g (g x)))) (x)]
  simp [coefficients, probeFun, map_add, add_assoc]

theorem badQuad5 (h : Encodes g m) :
    singles (fun x => g (g (g (g x))) = x + g (g x) ∧
      x + g x + g (g x) ∈ (topPart e k).ker) = jointPower e k m [true,false,true,false] [true,true] := by
  rw [← jointPower_eq h]
  apply freePair_singles_congr
  intro x
  rw [char_two (g (g (g (g x)))) (x + g (g x))]
  simp [coefficients, probeFun, map_add, add_assoc]

theorem badQuad3 (h : Encodes g m) :
    singles (fun x => g (g (g (g x))) = x + g x ∧
      x ∈ (topPart e k).ker) = jointPower e k m [true,true,false,false] [] := by
  rw [← jointPower_eq h]
  apply freePair_singles_congr
  intro x
  rw [char_two (g (g (g (g x)))) (x + g x)]
  simp [coefficients, probeFun, map_add, add_assoc]

theorem badQuad9 (h : Encodes g m) :
    singles (fun x => g (g (g (g x))) = x + g (g (g x)) ∧
      x ∈ (topPart e k).ker) = jointPower e k m [true,false,false,true] [] := by
  rw [← jointPower_eq h]
  apply freePair_singles_congr
  intro x
  rw [char_two (g (g (g (g x)))) (x + g (g (g x)))]
  simp [coefficients, probeFun, map_add, add_assoc]

theorem badQuad15 (h : Encodes g m) :
    singles (fun x => g (g (g (g x))) = x + g x + g (g x) + g (g (g x)) ∧
      x ∈ (topPart e k).ker) = jointPower e k m [true,true,true,true] [] := by
  rw [← jointPower_eq h]
  apply freePair_singles_congr
  intro x
  rw [char_two (g (g (g (g x)))) (x + g x + g (g x) + g (g (g x)))]
  simp [coefficients, probeFun, map_add, add_assoc]

def quadValue (e k : ℕ) (m : List ℕ) :=
  let a := powerCount (e+k) m [true]
  let b := jointPower e k m [true] []
  let c := powerCount (e+k) m [true,true]
  let t := jointPower e k m [true,true] []
  let s := powerCount (e+k) m [true,false]
  let h := jointPower e k m [true,false] [true]
  let u := powerCount (e+k) m [true,true,true] - jointPower e k m [true,true,true] [true,false]
  let v := powerCount (e+k) m [true,true,false] - jointPower e k m [true,true,false] []
  let w := powerCount (e+k) m [true,false,true] - jointPower e k m [true,false,true] []
  let q1 := powerCount (e+k) m [true,false,false,false] - jointPower e k m [true,false,false,false] [true,true,true]
  let q5 := powerCount (e+k) m [true,false,true,false] - jointPower e k m [true,false,true,false] [true,true]
  let q3 := powerCount (e+k) m [true,true,false,false] - jointPower e k m [true,true,false,false] []
  let q9 := powerCount (e+k) m [true,false,false,true] - jointPower e k m [true,false,false,true] []
  let q15 := powerCount (e+k) m [true,true,true,true] - jointPower e k m [true,true,true,true] []
  (a-b) * (a-2*b) * (a-4*b) * (a-8*b) +
  (1120 * ((a-b) * (a-2*b) * (c-t)) +
  (2880 * ((a-b) * v) +
  (2880 * ((a-b) * w) +
  (105 * ((s-h) * (a-2*b) * (a-4*b)) +
  (210 * ((s-h) * (s-2*h)) +
  (3360 * ((s-h) * (c-t)) +
  (1260 * (u * (a-2*b)) +
  (2520 * q1 +
  (112 * ((c-t) * (c-4*t)) +
  (1680 * q5 + (1344 * q3 + (1344 * q9 + 1344 * q15))))))))))))

set_option maxHeartbeats 4000000 in
theorem quadValue_eq (h : Encodes g m)
    (hp : ∀ x : Vec (e+k), x ∈ (topPart e k).ker ↔ g x ∈ (topPart e k).ker) :
    freeInner (topPart e k).ker g 4 = quadValue e k m := by
  rw [freeInner_reps _ g reps4]
  simp only [representatives, matrices4, weights4, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
    freeTerm_quad_id _ g hp, free_quads_id,
    freeTerm_quad_12 _ g hp, free_quads_12 _ g hp,
    freeTerm_quad_6 _ g hp, free_quads_6 _ g hp,
    freeTerm_quad_10 _ g hp, free_quads_10 _ g hp,
    freeTerm_quad_swap _ g hp, free_quads_swap _ g hp,
    freeTerm_quad_double _ g hp, free_quads_double,
    freeTerm_quad_mixed _ g hp, free_quads_mixed _ g hp,
    freeTerm_quad_7 _ g hp, free_quads_7 _ g hp,
    freeTerm_quad_c1 _ g hp, free_quads_c1,
    freeTerm_quad_cycle _ g hp, free_quads_cycle _ g hp,
    freeTerm_quad_c5 _ g hp, free_quads_c5,
    freeTerm_quad_c3 _ g hp, free_quads_c3,
    freeTerm_quad_c9 _ g hp, free_quads_c9,
    freeTerm_quad_c15 _ g hp, free_quads_c15,
    singles_id, badFixed h, badCycle h, badSwap h, badSeven h, badThree h, badFive h,
    badQuad1 h, badQuad5 h, badQuad3 h, badQuad9 h, badQuad15 h, solutions_eq_power h]
  rfl

theorem RightTable.count_quads {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}
    (h : RightTable (e+k) n ms gens route) (hs : ms.all (topStable e) = true) :
    number (quotientAction e k n ms) (freePredicate (topPart e k).ker 4) =
      (ms.map (quadValue e k)).sum / (n * 20160) :=
  h.count_by_values hs 4 _ (fun _ _ he hp => quadValue_eq he hp)

end Gruppen2048.Binary.Space
