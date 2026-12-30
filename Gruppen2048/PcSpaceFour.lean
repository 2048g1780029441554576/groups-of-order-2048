module

public import Gruppen2048.PcSpaceSystems4
public import Gruppen2048.PcSpaceValues

/-! Die Summe für vier Spalten. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ} {cs : List ℕ} {g : BasisChange d}

def valueFour (d : ℕ) (cs : List ℕ) : ℕ :=
  powerCount d cs [true] ^ 4 +
  (1120 * ((powerCount d cs [true] * powerCount d cs [true]) * powerCount d cs [true,true]) +
  (2880 * (powerCount d cs [true] * powerCount d cs [true,true,false]) +
  (2880 * (powerCount d cs [true] * powerCount d cs [true,false,true]) +
  (105 * (powerCount d cs [true,false] * (powerCount d cs [true] * powerCount d cs [true])) +
  (210 * (powerCount d cs [true,false] * powerCount d cs [true,false]) +
  (3360 * (powerCount d cs [true,false] * powerCount d cs [true,true]) +
  (1260 * (powerCount d cs [true,true,true] * powerCount d cs [true]) +
  (2520 * (powerCount d cs [true,false,false,false]) +
  (112 * (powerCount d cs [true,true] * powerCount d cs [true,true]) +
  (1680 * (powerCount d cs [true,false,true,false]) +
  (1344 * (powerCount d cs [true,true,false,false]) +
  (1344 * (powerCount d cs [true,false,false,true]) +
  (1344 * (powerCount d cs [true,true,true,true]))))))))))))))

theorem innerSum_4 (h : Encodes g cs) : innerSum g 4 = valueFour d cs := by
  rw [innerSum_reps g reps4]
  simp only [representatives, matrices4, weights4, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
    eval_quads_id,
    eval_quads_12,
    eval_quads_6,
    eval_quads_10,
    eval_quads_swap,
    eval_quads_double,
    eval_quads_mixed,
    eval_quads_7,
    eval_quads_c1,
    eval_quads_cycle,
    eval_quads_c5,
    eval_quads_c3,
    eval_quads_c9,
    eval_quads_c15, solutions_eq_power h]
  rfl

end Gruppen2048.Binary.Space
