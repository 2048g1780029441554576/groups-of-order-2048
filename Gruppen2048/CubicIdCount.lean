module

public import Gruppen2048.CubicIdPair
public import Gruppen2048.CubicLineMap
public import Gruppen2048.CubicSectionId
public import Gruppen2048.CubicPlanesId

/-! Der Beitrag der Identität kann unabhängig von einer Auswertung
der übrigen Konjugationsklassen berechnet werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

open Gruppen2048.Binary.Third.Interval Pairing
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] {d e m : ℕ}

def gaussian (n k : ℕ) := frames n k / frames k k

theorem id_between (I K : Submodule F V) (h : I ≤ K)
    (hi : Module.finrank F I ≤ e) (hk : e ≤ Module.finrank F K) :
    Nat.card (Between LinearMap.id I K e) =
      gaussian (Module.finrank F K - Module.finrank F I) (e - Module.finrank F I) := by
  have hn : e - Module.finrank F I ≤ Module.finrank F (SectionSpace I K) := by
    rw [section_dim I K h]
    omega
  rw [section_card _ _ _ (stable_id I) (stable_id K) h _ hi,section_id,
    planes_id _ hn,section_dim I K h,gaussian]

theorem change_one (d : ℕ) : changeCoeffs (1 : First d) 1 = LinearMap.id :=
  LinearMap.ext fun c => changeColumns_refl c

theorem id_total (I : Submodule F V) (Y : Submodule F (Module.Dual F V))
    [Fintype Y] (h : ∀ y : Y, I ≤ LinearMap.ker y.val)
    (hi : Module.finrank F I ≤ e) (he : e + 1 ≤ Module.finrank F V) :
    (∑ y : Y, Nat.card (Between LinearMap.id I (LinearMap.ker y.val) e)) =
      gaussian (Module.finrank F V - Module.finrank F I) (e - Module.finrank F I) +
      (2^Module.finrank F Y - 1) *
        gaussian (Module.finrank F V - 1 - Module.finrank F I) (e - Module.finrank F I) := by
  have hk (y : Y) : e ≤ Module.finrank F (LinearMap.ker y.val) := by
    by_cases hz : y.val = 0
    · rw [hz,LinearMap.ker_zero,finrank_top]
      omega
    · rw [ker_dim_dual _ hz]
      omega
  simp only [fun y => id_between I (LinearMap.ker y.val) (h y) hi (hk y)]
  exact sum_ker_planes I Y ker_dim_dual (fun n => gaussian n (e - Module.finrank F I))

def idValue (m e r : ℕ) :=
  gaussian (m-1) (e-1) + (2^(m-r) - 1) * gaussian (m-2) (e-1)

namespace LineKey

theorem id_dim (a : LineKey (1 : First d)) :
    Module.finrank F (restrictions 1 a.tensor) = if a.l = 0 then d else d-1 := by
  rw [tensor,line_restrictions 1 a.l a.b a.nz a.ne,change_one,sub_self,LinearMap.range_zero,
    sup_of_le_right bot_le,lineLinear_rank]

theorem id_value (he : 0 < e) (h6 : e ≤ 6) (hm : Module.finrank F (Coeffs d) = m)
    (h : e+1 ≤ m) (a : LineKey (1 : First d)) :
    (a.asKey he).value = if a.l = 0 then idValue m e d else idValue m e (d-1) := by
  let u := a.asKey he
  let := Fintype.ofFinite u.Y
  have hy : Module.finrank F u.Y = m - (if a.l = 0 then d else d-1) := by
    have hr := Subspace.finrank_add_finrank_dualAnnihilator_eq (restrictions 1 a.tensor)
    rw [a.id_dim,hm] at hr
    exact Nat.eq_sub_of_add_eq' hr
  rw [← u.value_eq h6]
  change (∑ y : u.Y, Nat.card (Between (changeCoeffs (1 : First d) 1) (tensorRows a.tensor)
    (LinearMap.ker y.val) e)) = _
  rw [change_one,id_total _ _ (fun y => (u.pair y).le) (a.rank.trans_le he) (h.trans_eq hm.symm),
    a.rank,hy,hm]
  split <;> rfl

theorem sum_identity [Fintype (LineKey (1 : First d))] (u v : ℕ) :
    (∑ a : LineKey (1 : First d), if a.l = 0 then u else v) =
      (2^d - 1)*u + (2^d - 1)*(((2^d - 2)*v)/2) := by
  let := Fintype.ofEquiv _ (covecEquiv d).symm
  have hc : Nat.card (Covec d) = 2^d := (Nat.card_congr (covecEquiv d)).trans (Nat.card_fin _)
  rw [sum_forms (fun l : Covec d => if l = 0 then u else v)]
  rw [← hc]
  refine sum_zero_split _ _ _ ?_ ?_
  · simp only [ite_true]
    have hz : (∑ b : Covec d, pick 0 b u) = 0 + (Nat.card (Covec d)-1)*u :=
      sum_zero_split (fun b : Covec d => pick 0 b u) 0 u (by simp [pick])
        (fun b hb => by simp [pick,hb])
    simpa only [zero_add] using hz
  · intro l hl
    simp only [ite_eq_right hl]
    rw [sum_pick l hl,hc]

end LineKey

end Gruppen2048.Binary.Third
