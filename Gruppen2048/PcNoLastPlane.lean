module

public import Gruppen2048.PcRankCert
public import Gruppen2048.PcLayerReady
public import Gruppen2048.PcLayerRows

/-! Eine Erweiterung mit keiner zulässigen Ebene trägt nichts zum Endprofil bei. -/

@[expose] public section

namespace Gruppen2048.PC

open Mark

theorem planeBases_eq_nil_of_bit {vs : List ℕ} (j : ℕ)
    (h : vs.all (fun v => v.testBit j) = true) : planeBases vs = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  obtain ⟨x,hx,y,hy,_,_,hz,_⟩ := mem_planeBases.mp hb
  have hall := List.all_eq_true.mp h
  have hz' := hall _ hz
  rw [Nat.testBit_xor, hall x hx, hall y hy] at hz'
  exact Bool.false_ne_true hz'

theorem LayerRow.next_ready {p : List ℕ} {k : ℕ} {rs ss : Code} {t : Code → ℕ → Bool}
    {gs : Moves} {bs : List ℕ} (row : LayerRow t k rs bs ss)
    (hm : Marked p rs gs) (hr : Ready p t rs) (hp : 0 < p.length) :
    Ready (p ++ [k]) (growsLayer rs.length k) ss := by
  obtain ⟨H,_,hh,xs,hx⟩ := hm.sound
  obtain ⟨G,_,hg,ys,hy⟩ := row.sound hx hh hp hr
  exact layer_ready hx hh hy hg row.bound row.size row.proj

theorem LayerRow.no_last_plane {p : List ℕ} {k : ℕ} {rs ss : Code} {t : Code → ℕ → Bool}
    {gs : Moves} {bs vs : List ℕ} (row : LayerRow t k rs bs ss)
    (hm : Marked p rs gs) (hr : Ready p t rs) (hp : 0 < p.length)
    (hv : viable ss (growsLayer rs.length k) = vs) (he : planeBases vs = []) :
    BasisBlock (p ++ [k]) 2 ss [] :=
  (planeBases_cover _).empty hv (row.next_ready hm hr hp) (by simp) he

end Gruppen2048.PC
