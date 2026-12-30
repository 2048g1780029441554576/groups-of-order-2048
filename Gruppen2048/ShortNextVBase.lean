module

public import Gruppen2048.PcFirstGrowth
public import Gruppen2048.PcMarkStage

set_option Elab.async false

@[expose] public section
namespace Gruppen2048.PC
set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

def shortElem5 : Code := [⟨0,[1, 2, 4, 8]⟩, ⟨0,[1, 2, 4]⟩, ⟨0,[1, 2]⟩, ⟨0,[1]⟩, ⟨0,[]⟩]

theorem shortElem5_bounded : Bounded shortElem5 := by simp [shortElem5, Bounded]

theorem shortElem5_ok : ok shortElem5 = true := by decide +kernel

theorem shortElem5_realizes : Realizes shortElem5 := realizes_of_ok shortElem5_ok

theorem Presents.shortElem5_sq {G : Type} [Group G] {xs : List G} (hp : Presents shortElem5 xs)
    (x : G) : x ^ 2 = 1 := by
  have he : ∀ i : Fin (2 ^ shortElem5.length), mul shortElem5 i.val i.val = 0 := by decide +kernel
  obtain ⟨i, rfl⟩ := hp.bij.2 x
  change word xs i.val ^ 2 = 1
  rw [sq, ← hp.rels.word_mul, he i, word_zero]

theorem shortElem5_cover {G : Type} [Group G] [Finite G] (hg : HasShape G [5]) :
    HasCode G shortElem5 := by
  obtain ⟨H, _, xs, hp⟩ := shortElem5_realizes
  have : Finite H := hp.finite
  have hc : Nat.card H = Nat.card G := by
    have hh := hg 0
    rw [series_zero, Subgroup.card_top] at hh
    exact hp.card.trans hh.symm
  obtain ⟨e⟩ := elementary_iso hc hp.shortElem5_sq
    (series_one_iff.mp (hg.series_eq_bot (by decide)))
  exact ⟨_, hp.map_equiv e⟩

theorem Presents.shortElem5_shape {H : Type} [Group H] {xs : List H}
    (hp : Presents shortElem5 xs) : HasShape H [5] := by
  intro i
  cases i with
  | zero =>
    rw [series_zero, Subgroup.card_top]
    exact hp.card
  | succ i =>
    have he := series_stays (Nat.succ_le_succ (Nat.zero_le i)) (series_one_iff.mpr hp.shortElem5_sq)
    rw [he, Subgroup.card_bot]
    simp

theorem shortReady5 : Ready [5] firstTest shortElem5 := by
  obtain ⟨H, _, xs, hp⟩ := shortElem5_realizes
  refine ⟨shortElem5_bounded, ?_⟩
  intro G _ bits ys z hq
  have h := hp.firstTest_iff hp.shortElem5_shape shortElem5_bounded hq
  exact ⟨h, fun ht => hp.lift_last hp.shortElem5_shape shortElem5_bounded hq (h.mpr ht)⟩

theorem shortStage5 : Stage [5] firstTest [shortElem5] where
  cover := fun _ _ _ hg => ⟨shortElem5, List.mem_singleton_self _, shortElem5_cover hg⟩
  ready := by
    intro rs hm
    obtain rfl := List.mem_singleton.mp hm
    -- Der zweite Zweig greift, falls die Stufe das Paar unmittelbar verlangt.
    first
      | exact shortReady5
      | exact ⟨shortReady5.1, shortReady5.2⟩
  sound := by
    intro rs hm
    obtain rfl := List.mem_singleton.mp hm
    obtain ⟨H, _, xs, hp⟩ := shortElem5_realizes
    exact ⟨H, _, hp.shortElem5_shape, _, hp⟩

theorem shortViable5 : viable shortElem5 firstTest = viable shortElem5 (fastLayer 0 5) := by
  obtain ⟨H, _, xs, h⟩ := shortElem5_realizes
  rw [viable_first h h.shortElem5_shape shortElem5_bounded rfl]
  exact fastLayer_of_check shortElem5_bounded rfl (by decide +kernel) rfl

#print axioms shortStage5
#print axioms shortViable5
end Gruppen2048.PC
