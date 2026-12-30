module

public import Gruppen2048.CubicWideMinimalPlanes

/-! A lower bound on the number of minimal planes suffices. Saturation
simultaneously certifies the plane counts, parent orders and coverage. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Moment

variable {d r h : ℕ} {I : Type} [Fintype I]

structure SupportList (h : ℕ) (s : I → Family d r) (c n : I → ℕ) : Prop where
  separate : ∀ i j (P : First d), movedSpace P (middleSpace (s i)) = middleSpace (s j) → i = j
  bound : ∀ i, c i * Nat.card (parent (s i)) ≤ frames d d
  planes : ∀ i, n i ≤ Nat.card (MinimalPlanes (s i) h)
  positive : ∀ i, 0 < c i ∧ 0 < n i
  mass : Nat.card (Root d r h) ≤ ∑ i, c i * (n i * frames h h)

namespace SupportList

variable {s : I → Family d r} {c n : I → ℕ} (H : SupportList h s c n)

include H

theorem separate' (i j : I) (P : First d) (hp : P • asMiddle (s i) = asMiddle (s j)) : i = j :=
  H.separate i j P (congrArg Subtype.val hp)

theorem bound' (i : I) :
    c i * Nat.card (MulAction.stabilizer (First d) (asMiddle (s i))) ≤ Nat.card (First d) := by
  rw [root_stabilizer,basis_count]
  exact H.bound i

theorem weight_le (i : I) : n i * frames h h ≤ rootWeight h (asMiddle (s i)) := by
  rw [rootWeight_planes]
  exact Nat.mul_le_mul_right _ (H.planes i)

theorem mass' : (∑ᶠ E : Middle d r, rootWeight h E) ≤
    ∑ i, c i * rootWeight h (asMiddle (s i)) := by
  rw [rootWeight_sum]
  exact H.mass.trans (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (H.weight_le i))

theorem cover (a : Root d r h) : ∃! i, Nonempty (ToRows (s i) a.val.E) := by
  have hn : Nonempty (RootAbove h (rootMiddle a)) := ⟨⟨a,rfl⟩⟩
  obtain ⟨i,P,hp⟩ := orbit_cover (rootWeight h) (rootWeight_move h) (fun i => asMiddle (s i))
    c H.separate' H.bound' H.mass' (rootMiddle a) ((Nat.card_pos (α := RootAbove h (rootMiddle a))).ne')
  have he : movedSpace P (middleSpace (s i)) = a.val.E := congrArg Subtype.val hp
  refine ⟨i,⟨⟨P,he⟩⟩,?_⟩
  rintro j ⟨⟨Q,hQ⟩⟩
  exact H.separate j i (P⁻¹*Q) (by rw [movedSpace_mul,hQ,← he,← movedSpace_mul,
    inv_mul_cancel,movedSpace_one])

theorem order (i : I) : c i * Nat.card (parent (s i)) = frames d d := by
  have hp : 0 < frames h h := by rw [← basis_count]; exact Nat.card_pos
  have hn := (Nat.mul_pos (H.positive i).2 hp).trans_le (H.weight_le i)
  have he := Witness.mass_exact (rootWeight h) (rootWeight_move h) (fun i => asMiddle (s i))
    c H.separate' H.bound' H.mass' i hn.ne'
  rw [root_stabilizer,basis_count] at he
  exact he

theorem count (i : I) : Nat.card (MinimalPlanes (s i) h) = n i := by
  have hp : 0 < frames h h := by rw [← basis_count]; exact Nat.card_pos
  have he := Witness.mass_le (rootWeight h) (rootWeight_move h) (fun i => asMiddle (s i))
    c H.separate' H.bound'
  rw [rootWeight_sum] at he
  have hl (j : I) (_ : j ∈ Finset.univ) := Nat.mul_le_mul_left (c j) (H.weight_le j)
  have hh := (Finset.sum_eq_sum_iff_of_le hl).mp
    (le_antisymm (Finset.sum_le_sum hl) (he.trans H.mass)) i (Finset.mem_univ _)
  rw [rootWeight_planes] at hh
  exact (Nat.eq_of_mul_eq_mul_right hp
    (Nat.eq_of_mul_eq_mul_left (H.positive i).1 hh)).symm

#print axioms cover
#print axioms order
#print axioms count

end SupportList

end Gruppen2048.Binary.Third.Wide
