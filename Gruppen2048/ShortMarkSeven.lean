module
public import Gruppen2048.ShortMarkAut

/-! Variante von FifthFull.chain_prim mit zusätzlichem Primindex 7 für 93123. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC State Descent Full
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {Q : Type} [Group Q] {rs : Code} {xs : List Q} {ms : Mark.Moves}
section
variable (hp : PC.Presents rs xs) {m : ℕ → ℕ → ℕ} (hm : Full.Rule rs xs m)
include hp hm
/-- Kettenstufe: Umkehrbilder, Bilder, Primzahl, Wörter für Potenz und Konjugierte. -/
def sevenOk (rs : Code) (m : ℕ → ℕ → ℕ) : List (List ℕ × List ℕ × ℕ × List (List ℕ)) → Bool
  | [] => true
  | (e,f,p,ws)::l => sevenOk rs m l && ((chk m rs e && (chk m rs f && (eqL (mulE m e f) (idE rs.length) && eqL (mulE m f e) (idE rs.length)))) &&
      ((Nat.beq p 2 || (Nat.beq p 3 || Nat.beq p 7)) && (eqL (powE rs.length m e p) (prE rs.length m (l.map Prod.fst) (ws.getD 0 [])) &&
        (List.range l.length).all fun i => eqL (mulE m e ((l.map Prod.fst).getD i [])) (mulE m (prE rs.length m (l.map Prod.fst) (ws.getD (i+1) [])) e))))

theorem seven_prim : ∀ l : List (List ℕ × List ℕ × ℕ × List (List ℕ)), sevenOk rs m l = true →
    ∃ gs : List ((Q ≃* Q) × ℕ), List.Forall₂ (fun t g => Im xs t.1 g.1 ∧ t.2.2.1 = g.2) l gs ∧ Prim gs
  | [],_ => ⟨[],.nil,trivial⟩
  | (e,f,p,ws)::l,h => by
    simp only [sevenOk,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.mem_range,Nat.beq_eq] at h
    obtain ⟨h0,⟨h1,h2,h3,h4⟩,h5,h6,h7⟩ := h
    obtain ⟨gs,a1,a2⟩ := seven_prim l h0
    obtain ⟨α,b1,b2⟩ := auto_of hp hm e f h1 h2 (eqL_eq h3) (eqL_eq h4)
    have hg : Im xs e α.symm := b1
    have hes : List.Forall₂ (Im xs) (l.map Prod.fst) (gs.map Prod.fst) := by
      rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]; exact a1.imp fun _ _ h => h.1
    refine ⟨(α.symm,p)::gs,.cons ⟨hg,rfl⟩ a1,prim_cons a2 ?_ ?_ ?_⟩
    · rcases h5 with rfl | rfl | rfl <;> decide +kernel
    · obtain ⟨g,c1,c2⟩ := Im.pr hp hm hes (ws.getD 0 [])
      rw [← eqL_eq h6] at c2
      rw [(hg.pow hp hm p).eq hp c2]; exact c1
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hk
      have hi' : i < (l.map Prod.fst).length := hes.length_eq ▸ hi
      have h8 := List.Forall₂.get hes hi' hi
      obtain ⟨g,c1,c2⟩ := Im.pr hp hm hes (ws.getD (i+1) [])
      have h9 := eqL_eq (h7 i (by simpa using hi'))
      have hd : (l.map Prod.fst).getD i [] = (l.map Prod.fst)[i] := by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']; rfl
      rw [hd] at h9
      have h10 := Im.mul hm hg h8
      have h11 := Im.mul hm c2 hg
      have h9' : mulE m e (l.map Prod.fst)[i] = _ := h9
      change Im xs (mulE m e (l.map Prod.fst)[i]) _ at h10
      rw [h9'] at h10
      have := h10.eq hp h11
      change α.symm * (gs.map Prod.fst)[i] * (α.symm)⁻¹ ∈ _
      have h12 : α.symm * (gs.map Prod.fst)[i] = g * α.symm := this
      rw [h12,mul_inv_cancel_right]; exact c1

end
theorem auts7 {m : ℕ → ℕ → ℕ} (hr : Full.Rule rs xs m) (hp : PC.Presents rs xs) (hm : Mark.Full rs ms) {chain : ChainData}
    (hc : sevenOk rs m chain = true) {ws : List (List ℕ)}
    (hw : ws.map (Full.prE rs.length m (chain.map Prod.fst)) = ms) :
    ∃ gs : List ((Q ≃* Q) × ℕ), List.Forall₂ (fun (t : List ℕ × ℕ) g =>
        Full.Im xs t.1 g.1 ∧ t.2 = g.2) (entries chain) gs ∧ Prim gs ∧ cl (gs.map Prod.fst) = ⊤ := by
  obtain ⟨gs,hg,hprim⟩ := seven_prim hp hr chain hc
  refine ⟨gs,by rw [entries,List.forall₂_map_left_iff]; exact hg,hprim,generate hp hm _ ?_⟩
  have h : List.Forall₂ (Full.Im xs) (chain.map Prod.fst) (gs.map Prod.fst) := by
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    exact hg.imp fun _ _ ht => ht.1
  intro a ha
  rw [← hw] at ha
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  exact Full.Im.pr hp hr h w

#print axioms auts7
end Gruppen2048.Fifth.ShortMark
