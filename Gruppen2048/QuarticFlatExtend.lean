module

public import Gruppen2048.QuarticFlatCochain

/-! A presentation criterion for the index-two model. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Point

open Third PcDouble

variable {n : ℕ} (a : Point n) (b : Vec 2)

theorem extend_iso {G : Type} [Group G] [Finite G] (hc : Nat.card G = 2^(n+5))
    (f : a.Kernel → G) (s : G) (hm : ∀ x y, f (x*y) = f x * f y)
    (ht : ∀ x, f (a.auto b x) * s = s * f x) (hr : f (a.root b) = s*s)
    (hi : ∀ x, f x = 1 → x = 1) (hn : ∀ x, f x * s ≠ 1) :
    Nonempty (a.GroupOf b ≃* G) := by
  let j : a.GroupOf b →* G := {
    toFun := fun u => if u.snd then f u.fst * s else f u.fst
    map_one' := by
      change f 1 = 1
      exact mul_left_cancel (a := f 1) (by rw [← hm,mul_one,mul_one])
    map_mul' := by
      rintro ⟨x,_|_⟩ ⟨y,_|_⟩ <;>
        simp only [mk_ff,mk_ft,mk_tf,mk_tt,Bool.false_eq_true,ite_false,ite_true,hm,hr,mul_assoc]
      · rw [ht]
      · rw [← mul_assoc (f (a.auto b y)),ht,mul_assoc] }
  have inj : Function.Injective j := by
    rw [injective_iff_map_eq_one]
    rintro ⟨x,_|_⟩ he
    · obtain rfl := hi x he
      rfl
    · exact (hn x he).elim
  exact ⟨MulEquiv.ofBijective j ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨inj,(a.card b).trans hc.symm⟩)⟩

end Gruppen2048.Binary.Fourth.Flat.Point
