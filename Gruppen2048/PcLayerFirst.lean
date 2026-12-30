module

public import Gruppen2048.PcLayerMarkProject
public import Gruppen2048.PcLayerMarkFixed

/-! Die Projektion auf die ersten zwei Bits erfasst für ein Profil mit
zwei Erzeugern genau den Quotienten nach P₁. -/

@[expose] public section

namespace Gruppen2048.PC

def elem2 : Code := [⟨0,[1]⟩,⟨0,[]⟩]

theorem elem2_realizes : Realizes elem2 := realizes_of_ok (by decide +kernel)

theorem Presents.elem2_sq {G : Type} [Group G] {xs : List G} (hp : Presents elem2 xs)
    (x : G) : x ^ 2 = 1 := by
  have he : ∀ i : Fin (2 ^ elem2.length), mul elem2 i.val i.val = 0 := by decide +kernel
  obtain ⟨i,rfl⟩ := hp.bij.2 x
  change word xs i.val ^ 2 = 1
  rw [sq, ← hp.rels.word_mul, he i, word_zero]

def firstTwo (ss : Code) :=
  isMap ss elem2 (Mark.ident 2 ++ List.replicate (ss.length - 2) 0)

theorem Presents.layer_first {G : Type} [Group G] {p : List ℕ} {ss : Code} {xs : List G}
    (hp : Presents ss xs) (hg : HasShape G (2 :: p)) (hm : firstTwo ss = true) :
    ∀ x ∈ xs.drop 2, x ∈ series G 1 := by
  have : Finite G := hp.finite
  have hl : ss.length = 2 + p.sum := by
    have hc := hg 0
    rw [series_zero,Subgroup.card_top,hp.card,List.drop_zero,List.sum_cons] at hc
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hc
  obtain ⟨H,_,ys,hq⟩ := elem2_realizes
  have ht : ss.length = elem2.length + (ss.length - 2) := by
    change ss.length = 2 + (ss.length - 2)
    omega
  obtain ⟨π,hπ,hk,_,htail⟩ := hq.layer_projection hp ht hm
  have hle : series G 1 ≤ π.ker :=
    (Subgroup.map_eq_bot_iff _).mp ((series_map π hπ 1).trans (series_one_iff.mpr hq.elem2_sq))
  have heq : Nat.card (series G 1) = Nat.card π.ker := by
    rw [hg 1,hk,hl,Nat.add_sub_cancel_left]
    rfl
  rw [Subgroup.eq_of_le_of_card_ge hle heq.symm.le]
  intro x hx
  exact (htail x).mpr (exists_word_eq_of_mem_gens _ hx)

end Gruppen2048.PC
