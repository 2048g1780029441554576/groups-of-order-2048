module

public import Gruppen2048.PcLayerShifts
public import Gruppen2048.PcLayerFirst

/-!
# Erzeugerwechsel über der festen Markierung einer Elterngruppe

Gleiche Projektionen der ursprünglichen Erzeuger genügen. Die zusätzlichen
Erzeuger liegen im Kern. Der daraus entstehende Automorphismus fixiert das
Endstück ab Position zwei, und die beiden verbleibenden Unterschiede lassen
sich als Wörter in den Kernerzeugern schreiben.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

theorem reach_layer_kernel {G H : Type} [Group G] [Group H]
    {rs ss : Code} {xs ys : List G} {ws : List H} {p : List ℕ} {k : ℕ}
    (hp : Presents rs ws) (hh : HasShape H (2::p)) (hg : HasShape G ((2::p) ++ [k]))
    (hx : Presents ss xs) (hy : Presents ss ys) (hn : 2 ≤ rs.length)
    (hl : ss.length = rs.length + k)
    (hm : isMap ss rs (ident rs.length ++ List.replicate k 0) = true)
    (hf : firstTwo ss = true) (π : G →* H) (hπ : Function.Surjective π)
    (hk : Nat.card π.ker = 2^k)
    (he : (xs.take rs.length).map π = (ys.take rs.length).map π) :
    Reach (layerShifts rs.length k) xs ys := by
  have : Finite G := hx.finite
  have hker := hg.layer_ker_eq hh π hπ hk
  have hxπ := (hp.layer_mark hx hl hm hg hh π hπ hk).2
  have hyπ := (hp.layer_mark hy hl hm hg hh π hπ hk).2
  have hmap : xs.map π = ys.map π := by
    have eq := congrArg₂ (fun us vs : List H => us ++ vs) he (hxπ.trans hyπ.symm)
    rwa [← List.map_append, ← List.map_append, List.take_append_drop,
      List.take_append_drop] at eq
  have ht := hx.tail_eq_of_projection hy hg π hker hmap 2
    (hx.layer_first (p := p ++ [k]) hg hf)
  have lx := hx.rels.length.trans hl
  have ly := hy.rels.length.trans hl
  apply reach_layerShifts hn lx ly ht
  intro i
  have hi : i.val < (xs.map π).length := by rw [List.length_map]; omega
  have heq := getElem_congr_coll (i := i.val) (w := hi) hmap
  rw [List.getElem_map, List.getElem_map] at heq
  have hd : ys[i.val] * xs[i.val]⁻¹ ∈ series G (2::p).length := by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, heq, mul_inv_cancel]
  obtain ⟨a,ha⟩ := (hp.layer_tail hh hx hg hl hm _).mp hd
  exact ⟨a,mul_inv_eq_iff_eq_mul.mp ha⟩

end Gruppen2048.PC.Mark
