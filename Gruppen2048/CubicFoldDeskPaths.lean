module

public import Gruppen2048.CubicFoldDeskBlock
public import Gruppen2048.CubicRouteMass

/-! A sorted block may use paths from any of the certified orbit representatives. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Desk

variable {d e lo hi n s : ℕ} {P : First d} {xs gs : List ℕ}
    {moves : List Route.Move} {roots : List Item}

def Ready (P : First d) (e : ℕ) (us : List Item) := ∀ u ∈ us, Valid P e u

theorem Ready.cons {u : Item} (h : Valid P e u) (hs : Ready P e roots) :
    Ready P e (u :: roots) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact h
  · exact hs v hv

def singles (vs : List ℕ) : List Item := vs.map fun x => ([x],0)

theorem Ready.lines (hg : DualColumns P gs) {vs : List ℕ}
    (h : vs.all (fun x => supportCheck d e gs [x]) = true) :
    Ready P e (singles vs) := by
  intro u hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  exact line hg (List.all_eq_true.mp h x hx)

abbrev Leg := ℕ × Route.Path

def follow (d : ℕ) (moves : List Route.Move) (roots : List Item) (p : Leg) :=
  travel d moves roots[p.1]! p.2

def checks (d : ℕ) (moves : List Route.Move) (roots : List Item)
    (ps : List Leg) (lo hi n s : ℕ) : Bool :=
  let us := ps.map (follow d moves roots)
  ps.all (fun p => decide (p.1 < roots.length) && p.2.all (fun j => decide (j < moves.length))) &&
    us.length == n && (us.map Prod.snd).sum == s && sorted hi lo (keys d us)

theorem paths (hx : Encodes P xs) (he : e ≤ 6)
    (hm : moves.all (Route.goodMove d xs) = true) (hr : Ready P e roots)
    (ps : List Leg) (hc : checks d moves roots ps lo hi n s = true) :
    Block P e lo hi n s := by
  simp only [checks,Bool.and_eq_true,beq_iff_eq] at hc
  refine ⟨ps.map (follow d moves roots),hc.1.1.2,hc.1.2,?_,sorted_ok hc.2⟩
  intro u hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  have hh := List.all_eq_true.mp hc.1.1.1 p hp
  rw [Bool.and_eq_true] at hh
  have hl : p.1 < roots.length := of_decide_eq_true hh.1
  refine travel_ok hx he hm ?_ hh.2
  exact hr _ (by rw [getElem!_pos roots _ hl]; exact List.getElem_mem hl)

theorem higher_mass (d e : ℕ) {ms : List (List ℕ)} {ws vs : List ℕ}
    (hl : ms.length = vs.length)
    (hc : ∀ i : Fin ms.length, Intrinsic.higherSum e (decode d ms[i.val]!) = vs[i.val]!) :
    Intrinsic.higherMass e (representatives d ms ws) =
      ((ws.zip vs).map (fun t => t.1 * t.2)).sum := by
  unfold Intrinsic.higherMass representatives
  rw [List.map_map]
  exact Route.mass_values (fun m => Intrinsic.higherSum e (decode d m)) ws hl hc

end Gruppen2048.Binary.Third.Pairing.Fold.Desk
