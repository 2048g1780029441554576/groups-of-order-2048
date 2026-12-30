module

public import Gruppen2048.CubicWideSeven
public import Gruppen2048.CubicWideData722_0
public import Gruppen2048.CubicWideData722_4

/-! The two parents whose solution space has dimension three. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Two

open Pairing Three

set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def j0 : Idx planes7 := ⟨[1,2],by decide⟩
def j4 : Idx planes7 := ⟨[2,4],by decide⟩

noncomputable def s0 := family722 j0
noncomputable def s4 := family722 j4

theorem rows0 : SolveRows places_good7 s0 [1,2] := family_rows _ (cover7.2.2.2 _ j0.property)
theorem rows4 : SolveRows places_good7 s4 [2,4] := family_rows _ (cover7.2.2.2 _ j4.property)

noncomputable def R0 : Shared s0 := sharedAt places_good7 rows0 0
  (fun i => ⟨i.val,by omega⟩) (fun i => ⟨i.val,by omega⟩)
  (fun _ _ he => Fin.ext (congrArg (fun z : Fin 7 => z.val) he))
  (by decide +kernel) (by decide +kernel)

noncomputable def R4 : Shared s4 := sharedAt places_good7 rows4 0
  (fun i => ⟨i.val+1,by omega⟩) (fun i => ⟨i.val+1,by omega⟩)
  (fun _ _ he => Fin.ext (Nat.succ.inj (congrArg Fin.val he)))
  (by decide +kernel) (by decide +kernel)

def data0 := bs2 ++ [[0,0]]
def data4 := bs3 ++ [[0,0]]

theorem dim0 : Module.finrank F (solveSpace s0) = 3 := by
  rw [solve_finrank_dim places_good7 rows0,solveTable7_eq]
  decide +kernel

theorem dim4 : Module.finrank F (solveSpace s4) = 3 := by
  rw [solve_finrank_dim places_good7 rows4,solveTable7_eq]
  decide +kernel

theorem redColumns {s : Family 7 2} (R : Shared s) (bs : List (List ℕ))
    (h : ∀ (i : Fin 7) (l : Fin 7) (k : Fin 2) (j : Fin 2),
      cut i (Three.action R (unit l) (unit k)) j = unpack 2 ((redB bs i)[l.val]!)[k.val]! j)
    (i : Fin 7) : SolutionColumns (slice R i) (redS i) (redB bs i) := by
  have hc : ∀ (i : Fin 7) (k : Fin 2) (j : Fin 2), cut i (square (unit k)) j =
      unpack 2 (redS i)[k.val]! j := by decide +kernel
  exact ⟨fun k => funext (hc i k),fun l k => funext (h i l k)⟩

theorem col0 : ∀ i, SolutionColumns (slice R0 i) (redS i) (redB data0 i) := redColumns R0 data0 (by decide +kernel)
theorem col4 : ∀ i, SolutionColumns (slice R4 i) (redS i) (redB data4 i) := redColumns R4 data4 (by decide +kernel)

theorem top0 (i : Fin 2) : Encodes (small i) (table0 i).top := by
  fin_cases i
  · exact encQ 0
  · exact encQ 5

theorem top4 (i : Fin 6) : Encodes (upper i) (table4 i).top := by
  fin_cases i <;> exact encA _

theorem block0 : BlockData s0 (coords 2 5) small :=
  blockSmall R0 (fun _ => rfl) (fun _ => rfl)

theorem block4 : BlockData s4 (coords 3 4) upper :=
  blockUpper R4 (fun _ => rfl) (fun _ => rfl)

theorem checks0 : ∀ i, (table0 i).tests = tests (keep i) [1,2] data0 := by decide +kernel

theorem checks4 : ∀ i, (table4 i).tests = tests i [2,4] data4 := by decide +kernel

theorem model0 (i : Fin 2) : Model block0 i (table0 i).top (table0 i).tests := by
  intro c cs hc b
  let P := block (coords 2 5) (small i) c (lowerOf 2 5 b)
  obtain ⟨hl,hw⟩ := moveSmall (n := 5) R0 (fun _ => rfl) (fun _ => rfl) i P
    (fun x => congrArg Prod.fst (block_apply _ _ _ _ x))
  rw [checks0]
  exact manyScore R0 (keep i) P hl hw rows0 col0 (columns_ok (top0 i) hc b) dim0
    (block0.element i c (lowerOf 2 5 b)).property

theorem model4 (i : Fin 6) : Model block4 i (table4 i).top (table4 i).tests := by
  intro c cs hc b
  let P := block (coords 3 4) (upper i) c (lowerOf 3 4 b)
  obtain ⟨hl,hw⟩ := moveUpper (n := 4) R4 (fun _ => rfl) (fun _ => rfl) i P
    (fun x => congrArg Prod.fst (block_apply _ _ _ _ x))
  rw [checks4]
  exact manyScore R4 i P hl hw rows4 col4 (columns_ok (top4 i) hc b) dim4
    (block4.element i c (lowerOf 3 4 b)).property

#print axioms model0
#print axioms model4

end Gruppen2048.Binary.Third.Wide.Two
