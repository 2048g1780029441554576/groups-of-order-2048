module

public import Gruppen2048.PcSquareSibling
public import Gruppen2048.PcSquareCandidates
public import Gruppen2048.PcRapidEdges

/-!
# Vollständige Erzeugerwechsel anhand von Quadratwerten

Zu jeder noch möglichen Abbildung der Restklassen wird ein Wort in
den geprüften Automorphismen angegeben. Nach der Ausführung dieses
Worts weichen die Erzeuger höchstens um zentrale Faktoren voneinander ab.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

def qPaths (e : Code) (autos : List Change) : List Images → List (List ℕ) → Bool
  | [], [] => true
  | b::bs, s::ss =>
    rapidPath e (autos.map (down e.length)) s (ident e.length) == b && qPaths e autos bs ss
  | _, _ => false

theorem qPaths_get {e : Code} {autos : List Change} {bs : List Images} {steps : List (List ℕ)}
    {b : Images} (h : qPaths e autos bs steps = true) (hm : b ∈ bs) :
    ∃ s, rapidPath e (autos.map (down e.length)) s (ident e.length) = b := by
  induction bs generalizing steps with
  | nil => contradiction
  | cons a bs ih =>
    cases steps with
    | nil => contradiction
    | cons s ss =>
      simp only [qPaths, Bool.and_eq_true, beq_iff_eq] at h
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨s,h.1⟩
      exact ih h.2 hm

theorem markedBySquares {H : Type} [Group H] {e r : Code} {us : List H} {bs : List ℕ}
    {k : ℕ} {t : Code → ℕ → Bool} {autos : List Change}
    {ps : List (ℕ × ℕ)} {steps : List (List ℕ)}
    (hr : LayerRow t k e bs r)
    (hu : Presents e us) (hh : HasShape H [e.length])
    (hready : Ready [e.length] t e)
    (ht : (List.range' e.length k).all (terminal r) = true)
    (hm : ∀ i < 2 ^ e.length, ∀ j < 2 ^ e.length, mul e i j = i ^^^ j)
    (hsub : layerShifts e.length k ⊆ layerShiftsMany e.length e.length k)
    (ha : autos.all (fun a => quickMap r r a.img a.pre) = true)
    (hp : ∀ p ∈ ps, p.1 < 2 ^ e.length ∧ p.2 < 2 ^ e.length)
    (hc : qPaths e autos (qBases e.length r ps) steps = true) :
    Marked [e.length,k] r (layerMovesMany e.length e.length k autos) := by
  refine ⟨hr.bound,hr.sound hu hh (by simp) hready,?_⟩
  intro G _ xs ys hx hy
  have : Finite G := hx.finite
  obtain ⟨π,f,hπ,hk,hg,_,_,hf,hw⟩ := hr.squareChange hr hu hh hready hx hy ht hm
  have hproj {zs : List G} (hz : Presents r zs) :
      Presents e ((zs.take e.length).map π) ∧ (zs.drop e.length).map π = List.replicate k 1 :=
    hu.layer_mark hz hr.size hr.proj hg hh π hπ hk
  obtain ⟨s,hs⟩ := qPaths_get hc (hf.mem_bases hp)
  rw [rapidPath_eq hu hready.1] at hs
  obtain ⟨zs,hz,hreach,he⟩ := layer_path π hproj hr.bound hx ha s (ident e.length)
  rw [hs,substW_ident (hproj hz).1.rels] at he
  have heq : (zs.take e.length).map π = (ys.take e.length).map π := by
    rw [← he, ← substW_ident (hproj hy).1.rels]
    unfold substW ident
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro i hi
    exact hw _ (Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hi))
  have hreach' : Reach (layerMovesMany e.length e.length k autos) xs zs := by
    apply hreach.mono
    intro g h
    exact List.mem_append.mpr ((List.mem_append.mp h).imp_right (fun hs => hsub hs))
  have hfirst : isMap r e (ident e.length ++ List.replicate (r.length-e.length) 0) = true := by
    rw [hr.size,Nat.add_sub_cancel_left]
    exact hr.proj
  exact hreach'.trans ((reach_layer_kernelMany hu hh hg hz hy le_rfl hr.size hr.proj
    ⟨H,_,us,hu,hh⟩ hfirst π hπ hk heq).mono (fun _ hm => List.mem_append_right _ hm))

end Gruppen2048.PC.Mark
