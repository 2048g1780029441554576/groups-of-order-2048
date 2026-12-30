module

public import Gruppen2048.PcSpaceSystems
public import Gruppen2048.PcSpaceConj
public import Gruppen2048.ExactTwo

/-!
# Gewichtete Beiträge der kleinen Basiswechsel

Die Vertreter und Klassengrößen stammen aus dem Beweis der zweiten Klasse.
Es sind nur die Nullitäten von höchstens sechs Polynomen der Zielmatrix nötig.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ} {cs : List ℕ} {g : BasisChange d}

def powerCount (d : ℕ) (cs : List ℕ) (p : List Bool) : ℕ :=
  2 ^ probeNumber d cs p

theorem solutions_eq_power (h : Encodes g cs) (p : List Bool) :
    solutions g p = powerCount d cs p := by
  rw [solutions, powerCount, h.probeNumber_eq]

def valueOne (d : ℕ) (cs : List ℕ) : ℕ :=
  powerCount d cs [true]

def valueTwo (d : ℕ) (cs : List ℕ) : ℕ :=
  let f := valueOne d cs
  f * f + (3 * powerCount d cs [true,false] + 2 * powerCount d cs [true,true])

def valueThree (d : ℕ) (cs : List ℕ) : ℕ :=
  let f := valueOne d cs
  f ^ 3 + (56 * (f * powerCount d cs [true,true]) +
    (21 * (powerCount d cs [true,false] * f) +
    (42 * powerCount d cs [true,true,true] +
    (24 * powerCount d cs [true,true,false] + 24 * powerCount d cs [true,false,true]))))

theorem innerSum_1 (h : Encodes g cs) : innerSum g 1 = valueOne d cs := by
  rw [innerSum_reps g reps1]
  simp only [representatives, matrices1, weights1, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
    eval_singles_id, solutions_eq_power h]
  rfl

theorem innerSum_2 (h : Encodes g cs) : innerSum g 2 = valueTwo d cs := by
  rw [innerSum_reps g reps2]
  simp only [representatives, matrices2, weights2, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
    eval_pairs_id,
    eval_pairs_swap,
    eval_pairs_cycle, solutions_eq_power h]
  rfl

theorem innerSum_3 (h : Encodes g cs) : innerSum g 3 = valueThree d cs := by
  rw [innerSum_reps g reps3]
  simp only [representatives, matrices3, weights3, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
    eval_triples_id,
    eval_triples_cycle,
    eval_triples_swap,
    eval_triples_seven,
    eval_triples_three,
    eval_triples_five, solutions_eq_power h]
  rfl

end Gruppen2048.Binary.Space
