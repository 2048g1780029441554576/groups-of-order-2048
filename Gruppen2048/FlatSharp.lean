module
public import Gruppen2048.FlatReject
public import Gruppen2048.FlatBadTests
@[expose] public section
namespace Gruppen2048.Flat.Image
open Binary Chain PC Table
variable {G : Type} [Group G] [Finite G] {d : ℕ}

theorem sharp3 {p : Frame G 5} (m : Image p d)
    (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) : m.j ≤ 2 := by
  obtain ⟨γ,l,h⟩ := p.table3
  apply m.strict he (mul_mem p.hw (Binary.sq_mem p.z))
    (series_antitone (by decide : 3 ≤ 4) (p.s _ p.hr))
  intro g hz hw
  obtain ⟨a,ha⟩ := p.word_surjective he ⟨g^2,p.core_le (Binary.sq_mem g)⟩
  refine h.reject (by rfl) (fun x y hh => (p.word_bijective he).1 (Subtype.ext hh))
    _ _ _ _ _ ?_ ?_ (all3 γ l) g a (congrArg Subtype.val ha) ?_ ?_
  · change p.w^1 * p.r^0 * p.z^0 = _
    simp
  · change p.w^0 * p.r^0 * p.z^1 = _
    simp
  · change _ = p.w^1 * p.r^2 * p.z^0
    rw [hw,pow_one,pow_zero,mul_one,(p.w_comm (series_antitone (by decide : 3 ≤ 4) (p.s _ p.hr))).eq]
  · change _ = p.w^1 * p.r^0 * p.z^3
    rw [hz,pow_one,pow_zero,mul_one,pow_succ p.z 2,mul_assoc]

theorem sharp4 {p : Frame G 6} (m : Image p d)
    (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) : m.j ≤ 3 := by
  obtain ⟨κ,γ,η,l,h⟩ := p.table4
  apply m.strict he p.hw (series_antitone (by decide : 3 ≤ 4) (p.s _ p.hr))
  intro g hz hw
  obtain ⟨a,ha⟩ := p.word_surjective he ⟨g^2,p.core_le (Binary.sq_mem g)⟩
  refine h.reject (by rfl) (fun x y hh => (p.word_bijective he).1 (Subtype.ext hh))
    _ _ _ _ _ ?_ ?_ (all4 κ γ η l) g a (congrArg Subtype.val ha) ?_ ?_
  · change p.w^1 * p.r^0 * p.z^0 = _
    simp
  · change p.w^0 * p.r^0 * p.z^1 = _
    simp
  · change _ = p.w^1 * p.r^2 * p.z^0
    rw [hw,pow_one,pow_zero,mul_one,(p.w_comm (series_antitone (by decide : 3 ≤ 4) (p.s _ p.hr))).eq]
  · change _ = p.w^1 * p.r^0 * p.z^1
    rw [hz,pow_one,pow_zero,mul_one,pow_one]

end Gruppen2048.Flat.Image
