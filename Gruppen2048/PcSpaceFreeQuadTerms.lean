module

public import Gruppen2048.PcSpaceFreeQuadDetection
import Mathlib.Tactic.FinCases

/-! Die vierzehn Klassen werden auf Bedingungen an wenigen Spaltensummen reduziert. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

set_option maxHeartbeats 2400000

private theorem bit1 (v : Fin 4 → Vec d) : ofColumns v (unpack 4 1) = v 0 := by
  rw [show unpack 4 1 = unit 0 by funext j; fin_cases j <;> rfl]
  simp only [ofColumns_unit]

private theorem bit2 (v : Fin 4 → Vec d) : ofColumns v (unpack 4 2) = v 1 := by
  rw [show unpack 4 2 = unit 1 by funext j; fin_cases j <;> rfl]
  simp only [ofColumns_unit]

private theorem bit3 (v : Fin 4 → Vec d) : ofColumns v (unpack 4 3) = v 0 + v 1 := by
  rw [show unpack 4 3 = unit 0 + unit 1 by funext j; fin_cases j <;> rfl]
  simp only [map_add, ofColumns_unit]

private theorem bit4 (v : Fin 4 → Vec d) : ofColumns v (unpack 4 4) = v 2 := by
  rw [show unpack 4 4 = unit 2 by funext j; fin_cases j <;> rfl]
  simp only [ofColumns_unit]

private theorem bit5 (v : Fin 4 → Vec d) : ofColumns v (unpack 4 5) = v 0 + v 2 := by
  rw [show unpack 4 5 = unit 0 + unit 2 by funext j; fin_cases j <;> rfl]
  simp only [map_add, ofColumns_unit]

private theorem bit6 (v : Fin 4 → Vec d) : ofColumns v (unpack 4 6) = v 1 + v 2 := by
  rw [show unpack 4 6 = unit 1 + unit 2 by funext j; fin_cases j <;> rfl]
  simp only [map_add, ofColumns_unit]

private theorem bit7 (v : Fin 4 → Vec d) : ofColumns v (unpack 4 7) = v 0 + v 1 + v 2 := by
  rw [show unpack 4 7 = unit 0 + unit 1 + unit 2 by funext j; fin_cases j <;> rfl]
  simp only [map_add, ofColumns_unit]

private theorem bit8 (v : Fin 4 → Vec d) : ofColumns v (unpack 4 8) = v 3 := by
  rw [show unpack 4 8 = unit 3 by funext j; fin_cases j <;> rfl]
  simp only [ofColumns_unit]

private theorem bit9 (v : Fin 4 → Vec d) : ofColumns v (unpack 4 9) = v 0 + v 3 := by
  rw [show unpack 4 9 = unit 0 + unit 3 by funext j; fin_cases j <;> rfl]
  simp only [map_add, ofColumns_unit]

private theorem bit10 (v : Fin 4 → Vec d) : ofColumns v (unpack 4 10) = v 1 + v 3 := by
  rw [show unpack 4 10 = unit 1 + unit 3 by funext j; fin_cases j <;> rfl]
  simp only [map_add, ofColumns_unit]

private theorem bit11 (v : Fin 4 → Vec d) : ofColumns v (unpack 4 11) = v 0 + v 1 + v 3 := by
  rw [show unpack 4 11 = unit 0 + unit 1 + unit 3 by funext j; fin_cases j <;> rfl]
  simp only [map_add, ofColumns_unit]

private theorem bit12 (v : Fin 4 → Vec d) : ofColumns v (unpack 4 12) = v 2 + v 3 := by
  rw [show unpack 4 12 = unit 2 + unit 3 by funext j; fin_cases j <;> rfl]
  simp only [map_add, ofColumns_unit]

private theorem bit13 (v : Fin 4 → Vec d) : ofColumns v (unpack 4 13) = v 0 + v 2 + v 3 := by
  rw [show unpack 4 13 = unit 0 + unit 2 + unit 3 by funext j; fin_cases j <;> rfl]
  simp only [map_add, ofColumns_unit]

private theorem bit14 (v : Fin 4 → Vec d) : ofColumns v (unpack 4 14) = v 1 + v 2 + v 3 := by
  rw [show unpack 4 14 = unit 1 + unit 2 + unit 3 by funext j; fin_cases j <;> rfl]
  simp only [map_add, ofColumns_unit]

private theorem bit15 (v : Fin 4 → Vec d) : ofColumns v (unpack 4 15) = v 0 + v 1 + v 2 + v 3 := by
  rw [show unpack 4 15 = unit 0 + unit 1 + unit 2 + unit 3 by funext j; fin_cases j <;> rfl]
  simp only [map_add, ofColumns_unit]

theorem freeTerm_quad_id (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeTerm K g (decode 4 [1,2,4,8]) =
    quads (fun x y z w => (FreeTriple K x y z ∧ w ∉ K ∧ x + w ∉ K ∧ y + w ∉ K ∧ x + y + w ∉ K ∧ z + w ∉ K ∧ x + z + w ∉ K ∧ y + z + w ∉ K ∧ x + y + z + w ∉ K) ∧ g x = x ∧ g y = y ∧ g z = z ∧ g w = w) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 4 [1,2,4,8])).2.2
  have e0 : decode 4 [1,2,4,8] (unit 0) = ![1,0,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 4 [1,2,4,8] (unit 1) = ![0,1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 4 [1,2,4,8] (unit 2) = ![0,0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e3 : decode 4 [1,2,4,8] (unit 3) = ![0,0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_quad_of_detection (targets := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])
    (ps := [[], [true], [true], [true], [true], [true], [true], [true], [true], [true], [true], [true], [true], [true], [true], [true]]) hp
    (decode_encodes (by decide +kernel : GoodMatrix 4 [1,2,4,8])) (by decide +kernel)
    (fun x y z w => FreeTriple K x y z ∧ w ∉ K ∧ x + w ∉ K ∧ y + w ∉ K ∧ x + y + w ∉ K ∧ z + w ∉ K ∧ x + z + w ∉ K ∧ y + z + w ∉ K ∧ x + y + z + w ∉ K) (fun x y z w => g x = x ∧ g y = y ∧ g z = z ∧ g w = w) ?_ ?_
  · intro v
    simp [bit1, bit2, bit3, bit4, bit5, bit6, bit7, bit8, bit9, bit10, bit11, bit12, bit13, bit14, bit15, FreeTriple, and_assoc]
  · intro v
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, e3]

theorem freeTerm_quad_12 (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeTerm K g (decode 4 [1,2,8,12]) =
    quads (fun x y z w => ((x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ (z ∉ K ∧ w ∉ K ∧ z + w ∉ K)) ∧ g x = x ∧ g y = y ∧ g z = w ∧ g w = z + w) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 4 [1,2,8,12])).2.2
  have e0 : decode 4 [1,2,8,12] (unit 0) = ![1,0,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 4 [1,2,8,12] (unit 1) = ![0,1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 4 [1,2,8,12] (unit 2) = ![0,0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e3 : decode 4 [1,2,8,12] (unit 3) = ![0,0,1,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_quad_of_detection (targets := [1, 2, 3, 4, 8, 12])
    (ps := [[], [true], [true], [true], [true], [true,true], [true,true], [true,true], [true], [true,true], [true,true], [true,true], [true], [true,true], [true,true], [true,true]]) hp
    (decode_encodes (by decide +kernel : GoodMatrix 4 [1,2,8,12])) (by decide +kernel)
    (fun x y z w => (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ (z ∉ K ∧ w ∉ K ∧ z + w ∉ K)) (fun x y z w => g x = x ∧ g y = y ∧ g z = w ∧ g w = z + w) ?_ ?_
  · intro v
    simp [bit1, bit2, bit3, bit4, bit8, bit12, and_assoc]
  · intro v
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, e3]

theorem freeTerm_quad_6 (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeTerm K g (decode 4 [1,4,8,6]) =
    quads (fun x y z w => (x ∉ K ∧ FreeTriple K y z w) ∧ g x = x ∧ g y = z ∧ g z = w ∧ g w = y + z) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 4 [1,4,8,6])).2.2
  have e0 : decode 4 [1,4,8,6] (unit 0) = ![1,0,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 4 [1,4,8,6] (unit 1) = ![0,0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 4 [1,4,8,6] (unit 2) = ![0,0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e3 : decode 4 [1,4,8,6] (unit 3) = ![0,1,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_quad_of_detection (targets := [1, 2, 4, 6, 8, 10, 12, 14])
    (ps := [[], [true], [true], [true,true], [true], [true,true], [true], [true,true], [true], [true,true], [true], [true,true], [true], [true,true], [true], [true,true]]) hp
    (decode_encodes (by decide +kernel : GoodMatrix 4 [1,4,8,6])) (by decide +kernel)
    (fun x y z w => x ∉ K ∧ FreeTriple K y z w) (fun x y z w => g x = x ∧ g y = z ∧ g z = w ∧ g w = y + z) ?_ ?_
  · intro v
    simp [bit1, bit2, bit4, bit6, bit8, bit10, bit12, bit14, FreeTriple, and_assoc]
  · intro v
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, e3]

theorem freeTerm_quad_10 (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeTerm K g (decode 4 [1,4,8,10]) =
    quads (fun x y z w => (x ∉ K ∧ FreeTriple K y z w) ∧ g x = x ∧ g y = z ∧ g z = w ∧ g w = y + w) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 4 [1,4,8,10])).2.2
  have e0 : decode 4 [1,4,8,10] (unit 0) = ![1,0,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 4 [1,4,8,10] (unit 1) = ![0,0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 4 [1,4,8,10] (unit 2) = ![0,0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e3 : decode 4 [1,4,8,10] (unit 3) = ![0,1,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_quad_of_detection (targets := [1, 2, 4, 6, 8, 10, 12, 14])
    (ps := [[], [true], [true], [true,true], [true], [true,true], [true], [true,true], [true], [true,true], [true], [true,true], [true], [true,true], [true], [true,true]]) hp
    (decode_encodes (by decide +kernel : GoodMatrix 4 [1,4,8,10])) (by decide +kernel)
    (fun x y z w => x ∉ K ∧ FreeTriple K y z w) (fun x y z w => g x = x ∧ g y = z ∧ g z = w ∧ g w = y + w) ?_ ?_
  · intro v
    simp [bit1, bit2, bit4, bit6, bit8, bit10, bit12, bit14, FreeTriple, and_assoc]
  · intro v
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, e3]

theorem freeTerm_quad_swap (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeTerm K g (decode 4 [2,1,4,8]) =
    quads (fun x y z w => (FreeTriple K x y z ∧ w ∉ K ∧ x + y + w ∉ K ∧ z + w ∉ K ∧ x + y + z + w ∉ K) ∧ g x = y ∧ g y = x ∧ g z = z ∧ g w = w) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 4 [2,1,4,8])).2.2
  have e0 : decode 4 [2,1,4,8] (unit 0) = ![0,1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 4 [2,1,4,8] (unit 1) = ![1,0,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 4 [2,1,4,8] (unit 2) = ![0,0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e3 : decode 4 [2,1,4,8] (unit 3) = ![0,0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_quad_of_detection (targets := [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15])
    (ps := [[], [true], [true], [true], [true], [true], [true], [true], [true], [true,true], [true,true], [true], [true], [true,true], [true,true], [true]]) hp
    (decode_encodes (by decide +kernel : GoodMatrix 4 [2,1,4,8])) (by decide +kernel)
    (fun x y z w => FreeTriple K x y z ∧ w ∉ K ∧ x + y + w ∉ K ∧ z + w ∉ K ∧ x + y + z + w ∉ K) (fun x y z w => g x = y ∧ g y = x ∧ g z = z ∧ g w = w) ?_ ?_
  · intro v
    simp [bit1, bit2, bit3, bit4, bit5, bit6, bit7, bit8, bit11, bit12, bit15, FreeTriple, and_assoc]
  · intro v
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, e3]

theorem freeTerm_quad_double (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeTerm K g (decode 4 [2,1,8,4]) =
    quads (fun x y z w => (x + y ∉ K ∧ z + w ∉ K ∧ x + y + (z + w) ∉ K) ∧ g x = y ∧ g y = x ∧ g z = w ∧ g w = z) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 4 [2,1,8,4])).2.2
  have e0 : decode 4 [2,1,8,4] (unit 0) = ![0,1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 4 [2,1,8,4] (unit 1) = ![1,0,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 4 [2,1,8,4] (unit 2) = ![0,0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e3 : decode 4 [2,1,8,4] (unit 3) = ![0,0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_quad_of_detection (targets := [3, 12, 15])
    (ps := [[], [true,true], [true,true], [true], [true,true], [true,true], [true,true], [true,true], [true,true], [true,true], [true,true], [true,true], [true], [true,true], [true,true], [true]]) hp
    (decode_encodes (by decide +kernel : GoodMatrix 4 [2,1,8,4])) (by decide +kernel)
    (fun x y z w => x + y ∉ K ∧ z + w ∉ K ∧ x + y + (z + w) ∉ K) (fun x y z w => g x = y ∧ g y = x ∧ g z = w ∧ g w = z) ?_ ?_
  · intro v
    simp [bit3, bit12, bit15, add_assoc]
  · intro v
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, e3]

theorem freeTerm_quad_mixed (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeTerm K g (decode 4 [2,1,8,12]) =
    quads (fun x y z w => ((x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ (z ∉ K ∧ w ∉ K ∧ z + w ∉ K)) ∧ g x = y ∧ g y = x ∧ g z = w ∧ g w = z + w) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 4 [2,1,8,12])).2.2
  have e0 : decode 4 [2,1,8,12] (unit 0) = ![0,1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 4 [2,1,8,12] (unit 1) = ![1,0,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 4 [2,1,8,12] (unit 2) = ![0,0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e3 : decode 4 [2,1,8,12] (unit 3) = ![0,0,1,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_quad_of_detection (targets := [1, 2, 3, 4, 8, 12])
    (ps := [[], [true], [true], [true], [true], [true,false,true], [true,false,true], [true,true], [true], [true,false,true], [true,false,true], [true,true], [true], [true,false,true], [true,false,true], [true,true]]) hp
    (decode_encodes (by decide +kernel : GoodMatrix 4 [2,1,8,12])) (by decide +kernel)
    (fun x y z w => (x ∉ K ∧ y ∉ K ∧ x + y ∉ K) ∧ (z ∉ K ∧ w ∉ K ∧ z + w ∉ K)) (fun x y z w => g x = y ∧ g y = x ∧ g z = w ∧ g w = z + w) ?_ ?_
  · intro v
    simp [bit1, bit2, bit3, bit4, bit8, bit12, and_assoc]
  · intro v
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, e3]

theorem freeTerm_quad_7 (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeTerm K g (decode 4 [2,4,7,8]) =
    quads (fun x y z w => (FreeTriple K x y z ∧ w ∉ K ∧ x + z + w ∉ K) ∧ g x = y ∧ g y = z ∧ g z = x + y + z ∧ g w = w) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 4 [2,4,7,8])).2.2
  have e0 : decode 4 [2,4,7,8] (unit 0) = ![0,1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 4 [2,4,7,8] (unit 1) = ![0,0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 4 [2,4,7,8] (unit 2) = ![1,1,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e3 : decode 4 [2,4,7,8] (unit 3) = ![0,0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_quad_of_detection (targets := [1, 2, 3, 4, 5, 6, 7, 8, 13])
    (ps := [[], [true], [true], [true], [true], [true], [true], [true], [true], [true,true], [true,true], [true,true], [true,true], [true], [true,true], [true,true]]) hp
    (decode_encodes (by decide +kernel : GoodMatrix 4 [2,4,7,8])) (by decide +kernel)
    (fun x y z w => FreeTriple K x y z ∧ w ∉ K ∧ x + z + w ∉ K) (fun x y z w => g x = y ∧ g y = z ∧ g z = x + y + z ∧ g w = w) ?_ ?_
  · intro v
    simp [bit1, bit2, bit3, bit4, bit5, bit6, bit7, bit8, bit13, FreeTriple, and_assoc]
  · intro v
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, e3, add_assoc]

theorem freeTerm_quad_c1 (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeTerm K g (decode 4 [2,4,8,1]) =
    quads (fun x y z w => (x + y + z + w ∉ K) ∧ g x = y ∧ g y = z ∧ g z = w ∧ g w = x) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 4 [2,4,8,1])).2.2
  have e0 : decode 4 [2,4,8,1] (unit 0) = ![0,1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 4 [2,4,8,1] (unit 1) = ![0,0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 4 [2,4,8,1] (unit 2) = ![0,0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e3 : decode 4 [2,4,8,1] (unit 3) = ![1,0,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_quad_of_detection (targets := [15])
    (ps := [[], [true,true,true,true], [true,true,true,true], [true,false,true], [true,true,true,true], [true,true], [true,false,true], [true,true,true,true], [true,true,true,true], [true,false,true], [true,true], [true,true,true,true], [true,false,true], [true,true,true,true], [true,true,true,true], [true]]) hp
    (decode_encodes (by decide +kernel : GoodMatrix 4 [2,4,8,1])) (by decide +kernel)
    (fun x y z w => x + y + z + w ∉ K) (fun x y z w => g x = y ∧ g y = z ∧ g z = w ∧ g w = x) ?_ ?_
  · intro v
    simp [bit15]
  · intro v
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, e3]

theorem freeTerm_quad_cycle (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeTerm K g (decode 4 [2,3,8,12]) =
    quads (fun x y z w => (x ∉ K ∧ z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) ∧ g x = y ∧ g y = x + y ∧ g z = w ∧ g w = z + w) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 4 [2,3,8,12])).2.2
  have e0 : decode 4 [2,3,8,12] (unit 0) = ![0,1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 4 [2,3,8,12] (unit 1) = ![1,1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 4 [2,3,8,12] (unit 2) = ![0,0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e3 : decode 4 [2,3,8,12] (unit 3) = ![0,0,1,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_quad_of_detection (targets := [1, 4, 5, 6, 7])
    (ps := [[], [true], [true,true], [false,true], [true], [true], [true], [true], [true,true], [true,true], [true,true], [true,true], [false,true], [false,true], [false,true], [false,true]]) hp
    (decode_encodes (by decide +kernel : GoodMatrix 4 [2,3,8,12])) (by decide +kernel)
    (fun x y z w => x ∉ K ∧ z ∉ K ∧ x + z ∉ K ∧ y + z ∉ K ∧ x + y + z ∉ K) (fun x y z w => g x = y ∧ g y = x + y ∧ g z = w ∧ g w = z + w) ?_ ?_
  · intro v
    simp [bit1, bit4, bit5, bit6, bit7]
  · intro v
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, e3]

theorem freeTerm_quad_c5 (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeTerm K g (decode 4 [2,4,8,5]) =
    quads (fun x y z w => (x + y + z ∉ K) ∧ g x = y ∧ g y = z ∧ g z = w ∧ g w = x + z) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 4 [2,4,8,5])).2.2
  have e0 : decode 4 [2,4,8,5] (unit 0) = ![0,1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 4 [2,4,8,5] (unit 1) = ![0,0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 4 [2,4,8,5] (unit 2) = ![0,0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e3 : decode 4 [2,4,8,5] (unit 3) = ![1,0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_quad_of_detection (targets := [7])
    (ps := [[], [true,true,true], [true,false,false,true], [false,true,true,true], [false,true,true,true], [true,false,false,true], [true,true,true], [true], [true,true,true], [false,true], [false,true,true,true], [true,false,false,true], [true,false,false,true], [false,true,true,true], [true,true], [true,true,true]]) hp
    (decode_encodes (by decide +kernel : GoodMatrix 4 [2,4,8,5])) (by decide +kernel)
    (fun x y z w => x + y + z ∉ K) (fun x y z w => g x = y ∧ g y = z ∧ g z = w ∧ g w = x + z) ?_ ?_
  · intro v
    simp [bit7]
  · intro v
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, e3]

theorem freeTerm_quad_c3 (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeTerm K g (decode 4 [2,4,8,3]) =
    quads (fun x y z w => (x ∉ K) ∧ g x = y ∧ g y = z ∧ g z = w ∧ g w = x + y) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 4 [2,4,8,3])).2.2
  have e0 : decode 4 [2,4,8,3] (unit 0) = ![0,1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 4 [2,4,8,3] (unit 1) = ![0,0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 4 [2,4,8,3] (unit 2) = ![0,0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e3 : decode 4 [2,4,8,3] (unit 3) = ![1,1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_quad_of_detection (targets := [1])
    (ps := [[], [true], [true,false,false,true], [false,true,true,true], [true,false,true,true], [true,true,false,true], [true,true,true], [false,true,true], [true,true,true,true], [false,true], [false,false,true,true], [true,false,true], [false,true,false,true], [false,false,true], [true,true], [false,false,false,true]]) hp
    (decode_encodes (by decide +kernel : GoodMatrix 4 [2,4,8,3])) (by decide +kernel)
    (fun x y z w => x ∉ K) (fun x y z w => g x = y ∧ g y = z ∧ g z = w ∧ g w = x + y) ?_ ?_
  · intro v
    simp [bit1]
  · intro v
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, e3]

theorem freeTerm_quad_c9 (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeTerm K g (decode 4 [2,4,8,9]) =
    quads (fun x y z w => (x ∉ K) ∧ g x = y ∧ g y = z ∧ g z = w ∧ g w = x + w) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 4 [2,4,8,9])).2.2
  have e0 : decode 4 [2,4,8,9] (unit 0) = ![0,1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 4 [2,4,8,9] (unit 1) = ![0,0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 4 [2,4,8,9] (unit 2) = ![0,0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e3 : decode 4 [2,4,8,9] (unit 3) = ![1,0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_quad_of_detection (targets := [1])
    (ps := [[], [true], [false,false,true,true], [false,false,false,true], [false,true,true], [true,true,true,true], [false,false,true], [false,true,true,true], [true,true], [true,false,true,true], [true,true,false,true], [false,true,false,true], [false,true], [true,false,false,true], [true,true,true], [true,false,true]]) hp
    (decode_encodes (by decide +kernel : GoodMatrix 4 [2,4,8,9])) (by decide +kernel)
    (fun x y z w => x ∉ K) (fun x y z w => g x = y ∧ g y = z ∧ g z = w ∧ g w = x + w) ?_ ?_
  · intro v
    simp [bit1]
  · intro v
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, e3]

theorem freeTerm_quad_c15 (K : Plane d) (g : BasisChange d)
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K) :
    freeTerm K g (decode 4 [2,4,8,15]) =
    quads (fun x y z w => (x ∉ K) ∧ g x = y ∧ g y = z ∧ g z = w ∧ g w = x + y + z + w) := by
  have he := (decode_encodes (by decide +kernel : GoodMatrix 4 [2,4,8,15])).2.2
  have e0 : decode 4 [2,4,8,15] (unit 0) = ![0,1,0,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e1 : decode 4 [2,4,8,15] (unit 1) = ![0,0,1,0] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e2 : decode 4 [2,4,8,15] (unit 2) = ![0,0,0,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  have e3 : decode 4 [2,4,8,15] (unit 3) = ![1,1,1,1] := by
    rw [he]
    funext j
    fin_cases j <;> rfl
  refine freeTerm_quad_of_detection (targets := [1])
    (ps := [[], [true], [true,true,true,true], [false,true,false,true], [false,false,false,true], [false,true,true], [true,false,true], [true,false,false,true], [false,false,true], [true,true,true], [true,true], [false,true,true,true], [true,false,true,true], [false,false,true,true], [true,true,false,true], [false,true]]) hp
    (decode_encodes (by decide +kernel : GoodMatrix 4 [2,4,8,15])) (by decide +kernel)
    (fun x y z w => x ∉ K) (fun x y z w => g x = y ∧ g y = z ∧ g z = w ∧ g w = x + y + z + w) ?_ ?_
  · intro v
    simp [bit1]
  · intro v
    simp [Fin.forall_fin_succ, Fin.sum_univ_succ, e0, e1, e2, e3, add_assoc]

end Gruppen2048.Binary.Space
