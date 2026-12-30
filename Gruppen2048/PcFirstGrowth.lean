module

public import Gruppen2048.PcInitial4
public import Gruppen2048.PcFastLayer

/-!
Für eine elementarabelsche Ausgangsgruppe ist das letzte Reihenglied die
ganze Gruppe. Der Wachstumstest braucht daher nur die Erzeuger und ihre
Kommutatoren zu prüfen.
-/

@[expose] public section

namespace Gruppen2048.PC

theorem viable_first {rs : Code} {d : ℕ} {H : Type} [Group H] {xs : List H}
    (hp : Presents rs xs) (hh : HasShape H [d]) (hb : Bounded rs) (hl : rs.length = d) :
    viable rs firstTest = viable rs (growsLayer 0 d) := by
  unfold viable
  apply List.filter_congr
  intro a ha
  obtain ⟨G, _, zs, hq⟩ := normal_sound hb ha
  obtain ⟨ys, z, hq'⟩ := split_lift (G:=G) (rs:=rs) (b:=a) ⟨zs, hq⟩
  have hfull : ∀ v : H, v ∈ series H ([] : List ℕ).length ↔ ∃ i : ℕ, v = word (xs.drop 0) i := by
    intro v
    rw [List.length_nil, series_zero, List.drop_zero]
    obtain ⟨i, hi⟩ := hp.bij.2 v
    exact iff_of_true (Subgroup.mem_top _) ⟨i.val, hi.symm⟩
  exact Bool.eq_iff_iff.mpr ((hp.firstTest_iff hh hb hq').symm.trans
    (hp.growsLayer_iff (p:=[]) (k:=d) hh (by omega) hfull hb hq'))

theorem viable_four : viable elem4 firstTest = viable elem4 (fastLayer 0 4) := by
  obtain ⟨H, _, xs, h⟩ := elem4_realizes
  rw [viable_first h h.elem4_shape elem4_bounded rfl]
  exact fastLayer_of_check elem4_bounded rfl (by decide +kernel) rfl

end Gruppen2048.PC
