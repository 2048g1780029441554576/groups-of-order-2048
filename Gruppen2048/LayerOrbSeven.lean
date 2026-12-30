module

public import Gruppen2048.LayerOrbSeparate
public import Gruppen2048.LayerOrbRank
public import Gruppen2048.LayerOrbChanges

/-! Die zwei Familien mit dreidimensionalem Lösungsraum. In beiden
Fällen scheidet der Quotient nach der Geraden 111 aus. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

open Third Third.Pairing Third.Wide Orb

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def shared6 : Shared F6.s := Three.sharedAt places_good5
  (rs := [1,2]) (orbSolveRows 6) 0
  (fun i => ⟨i.val,by omega⟩) (fun i => ⟨i.val,by omega⟩)
  (fun _ _ he => Fin.ext (congrArg (fun z : Fin 5 => z.val) he))
  (by decide +kernel) (by decide +kernel)

def shared10 : Shared F10.s := Three.sharedAt places_good5
  (rs := [2,4]) (orbSolveRows 10) 0
  (fun i => ⟨i.val+1,by omega⟩) (fun i => ⟨i.val+1,by omega⟩)
  (fun _ _ he => Fin.ext (Nat.succ.inj (congrArg Fin.val he)))
  (by decide +kernel) (by decide +kernel)

-- LayerOrbWitness.py missing

theorem orbMissing6 : Module.finrank F (allowed (Two.slice shared6 6)) ≤ 1 := by
  exact certificate (n := 15) (Two.slice shared6 6) (fun x => Sparse.ev F6.rows x x)
    (fun x => F6.cr x x)
    ![(0, 0, 1),(0, 0, 2),(0, 0, 3),(1, 1, 1),(1, 1, 2),(2, 1, 2),(1, 2, 1),(2, 2, 1),(1, 2, 2),(1, 4, 1),(1, 4, 2),(1, 8, 1),(1, 8, 2),(1, 16, 1),(1, 16, 2)]
    [240, 448, 40, 16, 192, 384, 512, 1024, 2048, 4096, 8192, 16384, 5, 36, 6]
    ![.inl (none,0),.inl (none,1),.inl (some 0,0),.inl (some 0,1),.inl (some 1,0),.inl (some 1,1),.inl (some 2,0),.inl (some 2,1),.inl (some 3,0),.inl (some 3,1),.inl (some 4,0),.inl (some 4,1),.inr (0,0),.inr (0,1),.inr (1,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem orbMissing10 : Module.finrank F (allowed (Two.slice shared10 6)) ≤ 0 := by
  exact certificate (n := 16) (Two.slice shared10 6) (fun x => Sparse.ev F10.rows x x)
    (fun x => F10.cr x x)
    ![(0, 0, 1),(0, 0, 2),(0, 0, 3),(1, 1, 1),(1, 1, 2),(1, 2, 1),(1, 2, 2),(2, 2, 2),(2, 3, 2),(1, 4, 1),(2, 4, 1),(1, 4, 2),(1, 8, 1),(1, 8, 2),(1, 16, 1),(1, 16, 2)]
    [2024, 3792, 264, 16, 416, 192, 1536, 3072, 4096, 8192, 16384, 32768, 5, 260, 4, 6]
    ![.inl (none,0),.inl (none,1),.inl (some 0,0),.inl (some 0,1),.inl (some 1,0),.inl (some 1,1),.inl (some 2,0),.inl (some 2,1),.inl (some 3,0),.inl (some 3,1),.inl (some 4,0),.inl (some 4,1),.inr (0,0),.inr (0,1),.inr (1,0),.inr (1,1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem orbPilotMove : ∃ g, (Two.slice shared6 0).Admits F8.frame.1 g := by
  exact checked _ _ (q := fun x => Sparse.ev F6.rows x x) (r := fun x => Sparse.ev F8.rows x x)
    (fun x => F6.cr x x) (fun x => F8.cr x x)
    (ps := [3,2,4,8,16]) (qs := [3,2]) (zs := [1,2]) (by decide +kernel)

#print axioms orbMissing6
#print axioms orbMissing10
#print axioms orbPilotMove

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
