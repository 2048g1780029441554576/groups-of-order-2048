module
public import Gruppen2048.FlatLCertPilot
public import Gruppen2048.FlatLCase0_0
public import Gruppen2048.FlatLCase0_4
public import Gruppen2048.FlatLCase3_0
public import Gruppen2048.FlatLCase3_4
public import Gruppen2048.FlatLCase4_0
public import Gruppen2048.FlatLCase4_4
public import Gruppen2048.FlatLCase7_0
public import Gruppen2048.FlatLCase7_4
public import Gruppen2048.FlatLCase8_0
public import Gruppen2048.FlatLCase8_4
public import Gruppen2048.FlatLCase11_0
public import Gruppen2048.FlatLCase11_4
public import Gruppen2048.FlatLCase12_0
public import Gruppen2048.FlatLCase12_4
public import Gruppen2048.FlatLCase15_0
public import Gruppen2048.FlatLCase15_4

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

private def moveBlock (k : Fin 11) (j : Fin 8) : Move := ⟨k.val+j.val*11,by omega⟩

theorem cases0 (m : Move) : Check 0 m ∧ IsMove 0 m := by
  let j : Fin 8 := ⟨m.val/11,by omega⟩
  let k : Fin 11 := ⟨m.val%11,by omega⟩
  have he : m = moveBlock k j := Fin.ext (by dsimp [moveBlock,k,j]; omega)
  rw [he]
  generalize j = t
  fin_cases t
  · exact move0_0 k
  · exact move0_1 k
  · exact move0_2 k
  · exact move0_3 k
  · exact move0_4 k
  · exact move0_5 k
  · exact move0_6 k
  · exact move0_7 k

theorem cases3 (m : Move) : Check 3 m ∧ IsMove 3 m := by
  let j : Fin 8 := ⟨m.val/11,by omega⟩
  let k : Fin 11 := ⟨m.val%11,by omega⟩
  have he : m = moveBlock k j := Fin.ext (by dsimp [moveBlock,k,j]; omega)
  rw [he]
  generalize j = t
  fin_cases t
  · exact move3_0 k
  · exact move3_1 k
  · exact move3_2 k
  · exact move3_3 k
  · exact move3_4 k
  · exact move3_5 k
  · exact move3_6 k
  · exact move3_7 k

theorem cases4 (m : Move) : Check 4 m ∧ IsMove 4 m := by
  let j : Fin 8 := ⟨m.val/11,by omega⟩
  let k : Fin 11 := ⟨m.val%11,by omega⟩
  have he : m = moveBlock k j := Fin.ext (by dsimp [moveBlock,k,j]; omega)
  rw [he]
  generalize j = t
  fin_cases t
  · exact move4_0 k
  · exact move4_1 k
  · exact move4_2 k
  · exact move4_3 k
  · exact move4_4 k
  · exact move4_5 k
  · exact move4_6 k
  · exact move4_7 k

theorem cases7 (m : Move) : Check 7 m ∧ IsMove 7 m := by
  let j : Fin 8 := ⟨m.val/11,by omega⟩
  let k : Fin 11 := ⟨m.val%11,by omega⟩
  have he : m = moveBlock k j := Fin.ext (by dsimp [moveBlock,k,j]; omega)
  rw [he]
  generalize j = t
  fin_cases t
  · exact move7_0 k
  · exact move7_1 k
  · exact move7_2 k
  · exact move7_3 k
  · exact move7_4 k
  · exact move7_5 k
  · exact move7_6 k
  · exact move7_7 k

theorem cases8 (m : Move) : Check 8 m ∧ IsMove 8 m := by
  let j : Fin 8 := ⟨m.val/11,by omega⟩
  let k : Fin 11 := ⟨m.val%11,by omega⟩
  have he : m = moveBlock k j := Fin.ext (by dsimp [moveBlock,k,j]; omega)
  rw [he]
  generalize j = t
  fin_cases t
  · exact move8_0 k
  · exact move8_1 k
  · exact move8_2 k
  · exact move8_3 k
  · exact move8_4 k
  · exact move8_5 k
  · exact move8_6 k
  · exact move8_7 k

theorem cases11 (m : Move) : Check 11 m ∧ IsMove 11 m := by
  let j : Fin 8 := ⟨m.val/11,by omega⟩
  let k : Fin 11 := ⟨m.val%11,by omega⟩
  have he : m = moveBlock k j := Fin.ext (by dsimp [moveBlock,k,j]; omega)
  rw [he]
  generalize j = t
  fin_cases t
  · exact move11_0 k
  · exact move11_1 k
  · exact move11_2 k
  · exact move11_3 k
  · exact move11_4 k
  · exact move11_5 k
  · exact move11_6 k
  · exact move11_7 k

theorem cases12 (m : Move) : Check 12 m ∧ IsMove 12 m := by
  let j : Fin 8 := ⟨m.val/11,by omega⟩
  let k : Fin 11 := ⟨m.val%11,by omega⟩
  have he : m = moveBlock k j := Fin.ext (by dsimp [moveBlock,k,j]; omega)
  rw [he]
  generalize j = t
  fin_cases t
  · exact move12_0 k
  · exact move12_1 k
  · exact move12_2 k
  · exact move12_3 k
  · exact move12_4 k
  · exact move12_5 k
  · exact move12_6 k
  · exact move12_7 k

theorem cases15 (m : Move) : Check 15 m ∧ IsMove 15 m := by
  let j : Fin 8 := ⟨m.val/11,by omega⟩
  let k : Fin 11 := ⟨m.val%11,by omega⟩
  have he : m = moveBlock k j := Fin.ext (by dsimp [moveBlock,k,j]; omega)
  rw [he]
  generalize j = t
  fin_cases t
  · exact move15_0 k
  · exact move15_1 k
  · exact move15_2 k
  · exact move15_3 k
  · exact move15_4 k
  · exact move15_5 k
  · exact move15_6 k
  · exact move15_7 k

theorem checked (i : I) (m : Move) : Check i m ∧ IsMove i m := by
  fin_cases i
  · exact cases0 m
  · have h : ¬ enabled 1 m := fun e => (Nat.not_lt_zero _ e.1)
    exact ⟨fun e => (h e).elim,fun e => (h e).elim⟩
  · have h : ¬ enabled 2 m := fun e => (Nat.not_lt_zero _ e.1)
    exact ⟨fun e => (h e).elim,fun e => (h e).elim⟩
  · exact cases3 m
  · exact cases4 m
  · have h : ¬ enabled 5 m := fun e => (Nat.not_lt_zero _ e.1)
    exact ⟨fun e => (h e).elim,fun e => (h e).elim⟩
  · have h : ¬ enabled 6 m := fun e => (Nat.not_lt_zero _ e.1)
    exact ⟨fun e => (h e).elim,fun e => (h e).elim⟩
  · exact cases7 m
  · exact cases8 m
  · have h : ¬ enabled 9 m := fun e => (Nat.not_lt_zero _ e.1)
    exact ⟨fun e => (h e).elim,fun e => (h e).elim⟩
  · have h : ¬ enabled 10 m := fun e => (Nat.not_lt_zero _ e.1)
    exact ⟨fun e => (h e).elim,fun e => (h e).elim⟩
  · exact cases11 m
  · exact cases12 m
  · have h : ¬ enabled 13 m := fun e => (Nat.not_lt_zero _ e.1)
    exact ⟨fun e => (h e).elim,fun e => (h e).elim⟩
  · have h : ¬ enabled 14 m := fun e => (Nat.not_lt_zero _ e.1)
    exact ⟨fun e => (h e).elim,fun e => (h e).elim⟩
  · exact cases15 m

end Gruppen2048.Flat.L
