module
public import Gruppen2048.FifthFull
public import Gruppen2048.PcMarkStage

/-! Eine geprüfte Kette genügt, wenn sie alle Züge der markierten
Präsentation enthält. Kein erneuter Ausschluss von Automorphismen. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC State Descent
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q : Type} [Group Q] {rs : Code} {xs : List Q} {ms : Mark.Moves}

theorem generate (hp : PC.Presents rs xs) (hm : Mark.Full rs ms) (H : Subgroup (Q ≃* Q))
    (h : ∀ a ∈ ms, ∃ α ∈ H, Full.Im xs a α) : H = ⊤ := by
  have reach {ys : List Q} (hy : Mark.Reach ms xs ys) : ∃ α ∈ H, xs.map α = ys := by
    induction hy with
    | refl => exact ⟨1,H.one_mem,by simp⟩
    | @step ys a _ ha ih =>
      obtain ⟨α,hα,rfl⟩ := ih
      obtain ⟨β,hβ,hb⟩ := h a ha
      refine ⟨α*β⁻¹,H.mul_mem hα (H.inv_mem hβ),?_⟩
      change xs.map (α ∘ β.symm) = Mark.substW (xs.map α.toMonoidHom) a
      rw [← List.map_map,hb,← Mark.substW_map]
      rfl
  apply (Subgroup.eq_top_iff' _).mpr
  intro α
  obtain ⟨g,hg,he⟩ := reach (hm hp (hp.map_equiv α))
  exact images_ext hp he ▸ hg

abbrev ChainData := List (List ℕ × List ℕ × ℕ × List (List ℕ))
def entries (chain : ChainData) := chain.map fun t => (t.1,t.2.2.1)

theorem auts {m : ℕ → ℕ → ℕ} (hr : Full.Rule rs xs m) (hp : PC.Presents rs xs) (hm : Mark.Full rs ms) {chain : ChainData}
    (hc : Full.chainOk rs m chain = true) {ws : List (List ℕ)}
    (hw : ws.map (Full.prE rs.length m (chain.map Prod.fst)) = ms) :
    ∃ gs : List ((Q ≃* Q) × ℕ), List.Forall₂ (fun (t : List ℕ × ℕ) g =>
        Full.Im xs t.1 g.1 ∧ t.2 = g.2) (entries chain) gs ∧ Prim gs ∧ cl (gs.map Prod.fst) = ⊤ := by
  obtain ⟨gs,hg,hprim⟩ := Full.chain_prim hp hr chain hc
  refine ⟨gs,by rw [entries,List.forall₂_map_left_iff]; exact hg,hprim,generate hp hm _ ?_⟩
  have h : List.Forall₂ (Full.Im xs) (chain.map Prod.fst) (gs.map Prod.fst) := by
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    exact hg.imp fun _ _ ht => ht.1
  intro a ha
  rw [← hw] at ha
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  exact Full.Im.pr hp hr h w

#print axioms auts
end Gruppen2048.Fifth.ShortMark
