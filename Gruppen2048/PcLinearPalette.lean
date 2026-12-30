module

public import Gruppen2048.PcLayerPalette

/-! Die Farbe ist ein linearer Bitfilter. Eine Summe gleicher Farben
kann daher keine zulässige Maske mit positiver Farbe sein. -/

@[expose] public section

namespace Gruppen2048.PC.Palette

def linearCheck (p : Palette) (k : ℕ) (vs : List ℕ) : Bool :=
  decide (p.colours.length + 1 ≤ 2 ^ k) &&
  p.select.all (fun c => p.colours.contains c) &&
  vs.all (fun x => p.colours.contains (p.colour x) && p.colour x != 0)

theorem check_of_linear {p : Palette} {k : ℕ} {vs : List ℕ}
    (h : p.linearCheck k vs = true) : p.check k vs = true := by
  simp only [linearCheck, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
    Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  refine ⟨?_, fun x hx => ⟨List.contains_iff_mem.mp (h.2 x hx).1, fun y _ => ?_⟩⟩
  · simpa only [List.contains_iff_mem] using h.1
  by_cases he : p.colour x = p.colour y
  · right
    intro hm
    apply (h.2 _ hm).2
    unfold colour at *
    rw [Nat.and_xor_distrib_right, he, Nat.xor_self]
  · exact Or.inl (Or.inr he)

end Gruppen2048.PC.Palette
