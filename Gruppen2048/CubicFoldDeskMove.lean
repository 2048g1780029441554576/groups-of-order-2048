module

public import Gruppen2048.CubicFoldDesk
public import Gruppen2048.CubicRouteWalk

/-! Ein mit der ersten Matrix vertauschender Basiswechsel erhält den
Beitrag eines geprüften Trägers. Die Wirkung wird nur auf den
Basisvektoren der Träger ausgeführt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Desk

variable {d e : ℕ} {P Q : First d} {xs : List ℕ} {moves : List Route.Move}

theorem image_allowed (h : P * Q = Q * P) {L : Submodule F (Target d)}
    (hl : allowedSupport P e L) : allowedSupport P e (L.map (pullPair Q)) := by
  have hr : Module.finrank F (L.map (pullPair Q)) = Module.finrank F L := by
    have hmap : L.map (pullPair Q) = LinearMap.range ((pullPair Q).comp L.subtype) := by
      rw [LinearMap.range_comp,Submodule.range_subtype]
    have hi : Function.Injective ((pullPair Q).comp L.subtype) :=
      fun x y h => Subtype.ext (pull_injective Q h)
    rw [hmap,LinearMap.finrank_range_of_inj hi]
  refine ⟨?_,hr.le.trans hl.2.1,?_⟩
  · intro hm
    exact hl.1 (Submodule.finrank_eq_zero.mp (hr.symm.trans (Submodule.finrank_eq_zero.mpr hm)))
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
    refine Submodule.mem_map.mpr ⟨pullPair P x,hl.2.2 x hx,?_⟩
    rw [← pullPair_mul,← pullPair_mul,h]

def push (d : ℕ) (g : Route.Move) (u : Item) : Item :=
  (u.1.map (actTarget d g.2),u.2)

theorem push_ok (hx : Encodes P xs) (he : e ≤ 6)
    {g : Route.Move} (hm : Route.goodMove d xs g = true)
    {u : Item} (hu : Valid P e u) : Valid P e (push d g u) := by
  obtain ⟨hg,hd,hc⟩ := Route.goodMove_split hm
  have hQ : Encodes (decode d g.1 : First d) g.1 := decode_encodes hg
  have h := commuteCheck_ok hx hQ hc
  have ht := image_allowed h hu.1
  unfold Valid push
  simp only [carrier_act (dualCheck_ok hQ hd)]
  exact ⟨ht,hu.2.trans (highPart_motion P h he ⟨_,hu.1⟩ ⟨_,ht⟩ rfl)⟩

def travel (d : ℕ) (moves : List Route.Move) (u : Item) : Route.Path → Item
  | [] => u
  | j :: js => push d moves[j]! (travel d moves u js)

theorem travel_ok (hx : Encodes P xs) (he : e ≤ 6)
    (hm : moves.all (Route.goodMove d xs) = true) {u : Item} (hu : Valid P e u)
    {js : Route.Path} (hj : js.all (fun j => decide (j < moves.length)) = true) :
    Valid P e (travel d moves u js) := by
  induction js with
  | nil => exact hu
  | cons j js ih =>
    rw [List.all_cons,Bool.and_eq_true] at hj
    have hl : j < moves.length := of_decide_eq_true hj.1
    exact push_ok hx he (List.all_eq_true.mp hm _ (Route.move_mem hl)) (ih hj.2)

end Gruppen2048.Binary.Third.Pairing.Fold.Desk
