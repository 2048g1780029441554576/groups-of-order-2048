module

public import Gruppen2048.QuarticFlatDecoration

/-! A basis-free description of the matching and stabilizer tests for one radical coordinate. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third Third.Pairing

variable {d : ℕ} {a a' : Base d 3} {b : Pattern a} {b' : Pattern a'} {g : BasisChange d}

structure Flags (b : Pattern a) (b' : Pattern a') (g : BasisChange d) : Prop where
  char : pullForm g a.C = a'.C
  plane : ∀ l ∈ b.plane, pullForm g l ∈ b'.plane
  row : changeCoeffs g 1 b.row - b'.row ∈ b'.lower
  mark : pullForm g b.n = b'.n ∨ pullForm g b.n = b'.n + a'.C
  decoration : changeCoeffs g 1 b.decoration = b'.decoration

theorem flags_iff : Flags b b' g ↔ ∃ B, Correspond b b' g B := by
  constructor
  · intro h
    obtain ⟨B,⟨hB,hr⟩,_⟩ := rebuild h.char h.plane h.row
    have hc (v) : a'.C (g v) = a.C v := by
      rw [← h.char]
      exact congrArg a.C (g.symm_apply_apply _)
    refine ⟨B,hc,hB,hr,square_of_decoration hB hr h.decoration,fun v hv => ?_⟩
    have hn := (restriction_eq a' _ _).mpr h.mark (g v) ((hc v).trans hv)
    exact hn.symm.trans (congrArg b.n (g.symm_apply_apply _))
  rintro ⟨B,h⟩
  exact ⟨h.character,fun _ => h.plane,h.row,h.mark_class,h.decoration⟩

theorem key_flags : b.key = b'.key ↔ Flags b b' 1 := key_eq.trans flags_iff.symm

theorem fixed_flags : Nonempty (b.Fixed g) ↔ Flags b b g := by
  rw [fixed_iff_stable rfl,flags_iff]
  exact ⟨fun ⟨B,h⟩ => ⟨B,h.correspond⟩,
    fun ⟨B,h⟩ => ⟨B,h.char,h.preserves,h.axis,h.square,h.mark⟩⟩

theorem flags_weight (h : Flags b b g) : Nat.card (b.Fixed g) = b.weight g :=
  b.fixed_card g rfl (fixed_flags.mpr h)

theorem flags_zero (h : ¬ Flags b b g) : Nat.card (b.Fixed g) = 0 := by
  let : IsEmpty (b.Fixed g) := not_nonempty_iff.mp (mt fixed_flags.mp h)
  simp

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
