module

public import Gruppen2048.PcBlockSize

/-! Die Zwischenstufen verwenden dieselbe Isomorphierelation wie das Endziel.
Für Ordnung 2^m wählen wir Gruppentafeln mit genau 2^m Elementen. -/

@[expose] public section

namespace Gruppen2048.PC

def ShapedTypes (n : ℕ) (p : List ℕ) :=
  {u : Types n // ∃ a : Law n, isoType a = u ∧ HasShape (Carrier a) p}

theorem BlockSize.card_shaped {p : List ℕ} {k n m : ℕ} {rs : List Code}
    {t : Code → ℕ → Bool} (h : BlockSize p k rs n) (s : Stage p t rs)
    (ha : rs.Pairwise Apart) (hm : 2 ^ (p ++ [k]).sum = m) :
    Nat.card (ShapedTypes m (p ++ [k])) = n := by
  obtain ⟨cs,hb,rfl⟩ := h
  have key : ∀ i : Fin cs.length, ∃ a : Law m,
      HasShape (Carrier a) (p ++ [k]) ∧ HasBasis p k (Carrier a) (cs.get i) := by
    intro i
    obtain ⟨G, _, hg, hc⟩ := hb.sound (List.get_mem cs i)
    have hcard := (shape_card hg).trans hm
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [shape_card hg]; exact pow_ne_zero _ (by decide))
    obtain ⟨a, ⟨e⟩⟩ := represented G hcard
    exact ⟨a, shape_of_iso e.symm hg, hc.iso e.symm⟩
  choose a hg hc using key
  let f : Fin cs.length → ShapedTypes m (p ++ [k]) :=
    fun i => ⟨isoType (a i), a i, rfl, hg i⟩
  have hf : Function.Injective f := by
    intro i j he
    have his : isoType (a i) = isoType (a j) := congrArg Subtype.val he
    obtain ⟨e⟩ := (isoType_eq_iff _ _).mp his
    exact label_index_unique _ cs (@HasBasis p k) (hb.pairwise ha)
      (hg j) ((hc i).iso e) (hc j)
  have hs : Function.Surjective f := by
    rintro ⟨_, b, rfl, hshape⟩
    obtain ⟨c, hmem, hbas⟩ := hb.cover s hshape
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
    exact ⟨i, Subtype.ext ((isoType_eq_iff _ _).mpr
      (hb.unique hmem (hg i) hshape (hc i) hbas))⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)).symm.trans (Nat.card_fin _)

end Gruppen2048.PC
