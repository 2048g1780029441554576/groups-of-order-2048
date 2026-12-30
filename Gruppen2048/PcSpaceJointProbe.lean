module

public import Gruppen2048.PcSpaceJointRank
public import Gruppen2048.PcSpaceQuotPart
public import Gruppen2048.PcSpaceFreeTwo

/-! Die drei Ausschlusszahlen sind Kerngrößen zweier simultaner
Polynomgleichungen. Die zweite Gleichung gilt im Quotienten. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {e k d : ℕ} {m : List ℕ} {g : BasisChange (e+k)}

def jointPower (e k : ℕ) (m : List ℕ) (p q : List Bool) : ℕ :=
  2 ^ ((e+k) - bitRank ((List.range (e+k)).map fun i =>
    joinBits (e+k) (evalBits m (2^i) p) ((evalBits m (2^i) q) >>> e)))

theorem jointPower_eq (h : Encodes g m) (p q : List Bool) :
    singles (fun x => probeFun g (coefficients p) x = 0 ∧
      probeFun g (coefficients q) x ∈ (topPart e k).ker) = jointPower e k m p q := by
  apply stacked_count (probe g (coefficients p))
    ((topPart e k).comp (probe g (coefficients q)))
    (fun i => evalBits m (2^i) p) (fun i => (evalBits m (2^i) q) >>> e)
  · intro i
    refine ⟨evalBits_lt h.2.1 (Nat.pow_lt_pow_right (by decide) i.isLt) p, ?_⟩
    rw [h.eval,unpack_pow]
    rfl
  · intro i
    constructor
    · rw [Nat.shiftRight_eq_div_pow]
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mpr
      rw [← pow_add,Nat.add_comm k e]
      exact evalBits_lt h.2.1 (Nat.pow_lt_pow_right (by decide) i.isLt) q
    · rw [← topPart_unpack, h.eval,unpack_pow]
      rfl

private theorem eq_add_zero (x y : Vec d) : x = y ↔ y + x = 0 := by
  have ha : x + x = 0 := by
    have hh : ∀ a : F, a + a = 0 := by decide
    funext j
    exact hh (x j)
  exact ⟨fun h => h ▸ ha, fun h => (add_right_cancel (ha.trans h.symm))⟩

theorem badFixed (h : Encodes g m) :
    singles (fun x => g x = x ∧ x ∈ (topPart e k).ker) =
      jointPower e k m [true] [] := by
  rw [← jointPower_eq h]
  apply freePair_singles_congr
  intro x
  rw [eq_add_zero (g x) x]
  simp [coefficients, probeFun]

theorem badSwap (h : Encodes g m) :
    singles (fun x => g (g x) = x ∧ x + g x ∈ (topPart e k).ker) =
      jointPower e k m [true,false] [true] := by
  rw [← jointPower_eq h]
  apply freePair_singles_congr
  intro x
  rw [eq_add_zero (g (g x)) x]
  simp [coefficients, probeFun]

theorem badCycle (h : Encodes g m) :
    singles (fun x => g (g x) = x + g x ∧ x ∈ (topPart e k).ker) =
      jointPower e k m [true,true] [] := by
  rw [← jointPower_eq h]
  apply freePair_singles_congr
  intro x
  rw [eq_add_zero (g (g x)) (x + g x)]
  simp [coefficients, probeFun, map_add,add_assoc]

def pairValue (e k : ℕ) (m : List ℕ) :=
  let a := powerCount (e+k) m [true]
  let b := jointPower e k m [true] []
  (a-b) * (a-2*b) +
    3 * (powerCount (e+k) m [true,false] - jointPower e k m [true,false] [true]) +
    2 * (powerCount (e+k) m [true,true] - jointPower e k m [true,true] [])

theorem pairValue_eq (h : Encodes g m)
    (hp : ∀ x : Vec (e+k), x ∈ (topPart e k).ker ↔ g x ∈ (topPart e k).ker) :
    freeInner (topPart e k).ker g 2 = pairValue e k m := by
  rw [freeInner_two _ g hp]
  simp only [pairValue,badFixed h,badCycle h,badSwap h,solutions_eq_power h]

end Gruppen2048.Binary.Space
