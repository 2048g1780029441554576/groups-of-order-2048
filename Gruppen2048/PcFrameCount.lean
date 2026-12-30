module

public import Gruppen2048.PcFrameSame
public import Gruppen2048.PcFrameMass

/-! Bestimmung der Anzahl der Erweiterungen mit zweidimensionaler letzter Schicht. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary Mark

variable {d : ℕ} {p bs : List ℕ} {rs : Code} {t : Code → ℕ → Bool}

theorem Step.of_packed {cs g pre ws : List ℕ} (hi : Function.Injective (bitMap d cs))
    (hl : bs.length = d) (hd : 0 < d) (hb : Bounded rs)
    (hn : ∀ b ∈ bs, b ∈ normalBits rs)
    (hg : quickMap rs rs g pre = true)
    (hc : packedCheck rs g ws (unitPairs d bs cs) = true) :
    Step rs bs g (bitMap d cs) := by
  refine ⟨hi,?_⟩
  intro H _ xs hp
  obtain ⟨hm,hcov⟩ := quickMap_sound (show Realizes rs from ⟨H,_,xs,hp⟩) hb hg
  have hq := presents_substW hp rfl hm hcov
  refine ⟨hq,?_⟩
  intro x
  obtain ⟨A,_,π,ws',vs,z,hw,hwm,hz,hv,hvm⟩ := packedLinear hp hq hb hl hd hn hc x
  exact line_change_of_model π hw hwm hz hv hvm hz

theorem Chart.count {I : Type} [Fintype I] {gs : Moves}
    (hc : Chart d bs (viable rs t)) (hst : Stage p t [rs]) (hm : Marked p rs gs)
    (hpos : 0 < p.length) (hp : ∀ x ∈ p ++ [2], 0 < x) (ht : (p ++ [2]).sum = 11)
    (A : I → Vec d →ₗ[F] Vec d)
    (hk : ∀ i, Keeps p rs bs (A i)) (hs : CompleteSteps rs bs gs A) :
    ∑ i : I, frameCount (fixedVectors (A i)) (fixedVectors ((A i).comp (A i)))
      (rotatingVectors (A i)) = profileCount (p ++ [2]) * (Fintype.card I * 6) := by
  obtain ⟨H,_,hh,xs,hx⟩ := hm.sound
  have hr := hst.ready _ List.mem_cons_self
  refine mass_of_frames A (fun i => (hk i).1) (p ++ [2])
    (fun G _ q => HasBasis p 2 G (rs,frameBits bs q)) hp ht ?_ ?_ ?_ ?_ ?_ ?_
  · intro G _ _ hg
    obtain ⟨r,hrr,hc'⟩ := hst.cover _ hg.layer_parent
    obtain rfl := List.mem_singleton.mp hrr
    obtain ⟨l,hl,he⟩ := (planeBases_cover (viable _ _)).candidates rfl
      (fun _ h => plane_good h) hg hpos hr hc'
    obtain ⟨q,rfl⟩ := hc.covers hl
    exact ⟨q,he⟩
  · intro q
    exact (hc.good q).sound hx hh hr
  · intro G K _ _ q h e
    exact h.iso e
  · intro G K _ _ _ _ q hg hK h h'
    exact (hc.good q).unique hx hh hpos hr hg hK h h'
  · intro G _ _ q _ h ij
    let r : Frame d := ⟨_,twist_good (A ij.1) (hk ij.1).1 0 q⟩
    exact hc.reorient (j := ij.2) (q := r) rfl ((hk ij.1).2 (q := q) (r := r) rfl h)
  · intro G _ _ q r hg h h'
    exact hs.same hc hm hr hpos hg h h'

end Gruppen2048.PC.Plane
