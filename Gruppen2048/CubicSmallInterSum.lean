module

public import Gruppen2048.CubicSmallOnto

/-! The induced map on the last layer is unique. Group the sum over
surjections by that map and then by its conjugacy class. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Inter

open Pairing Wide Wide.Three Support
open scoped Classical

variable {d e t h : ℕ} {s : Family d e} {D : Codes} {tab : ℕ → ℕ × ℕ}

def Holds (Y : First t) (Z : First h) (p : Map t h) : Prop :=
  ∀ v, Z (p v) = p (Y v)

variable (M : Setup s t D tab) {P : First d} {Y : First t}

theorem unique (p : Onto t h) {Z W : First h} (hz : Holds Y Z p.val)
    (hw : Holds Y W p.val) : Z = W := by
  refine LinearEquiv.ext fun v => ?_
  obtain ⟨x,rfl⟩ := p.property v
  exact (hz x).trans (hw x).symm

theorem absent (hg : M.Good P Y) (p : Onto t h) (hn : ¬∃ Z, Holds Y Z p.val) :
    score (model M.T p) P = 0 := by
  obtain ⟨_,Q,hq,hS,hB⟩ := hg
  refine score_zero _ _ ?_
  rintro ⟨⟨⟨R,Q',Z⟩,ha⟩,he⟩
  change (model M.T p).Admits (model M.T p) (R,Q',Z) at ha
  change R = P at he
  subst R
  have hQ := middle_match_unique s s P Q Q' hq ha.quad_eq
  subst Q'
  have hz : Z.toLinearMap.comp p.val = p.val.comp Y.toLinearMap := by
    apply solve_values_ext M.T.full
    · intro v
      change Z (p.val (M.T.S v)) = p.val (Y (M.T.S v))
      rw [hS]
      exact ha.square_eq v
    · intro x v
      change Z (p.val (M.T.B x v)) = p.val (Y (M.T.B x v))
      rw [hB]
      exact ha.action_eq x v
  exact hn ⟨Z,fun v => LinearMap.congr_fun hz v⟩

noncomputable def piece (T : Universal s t) (P : First d) (Y : First t) (Z : First h)
    (p : Onto t h) := if Holds Y Z p.val then score (model T p) P else 0

theorem partition [Fintype (First h)] (hg : M.Good P Y) (p : Onto t h) :
    (∑ Z : First h, piece M.T P Y Z p) = score (model M.T p) P := by
  by_cases hh : ∃ Z, Holds Y Z p.val
  · obtain ⟨Z,hZ⟩ := hh
    rw [Finset.sum_eq_single Z,piece,ite_eq_left hZ]
    · intro W _ hn
      exact ite_eq_right (fun hw => hn (unique p hw hZ))
    · simp
  · rw [absent M hg p hh]
    exact Finset.sum_eq_zero fun Z _ => ite_eq_right (fun hz => hh ⟨Z,hz⟩)

def change (R : First h) : Equiv.Perm (Onto t h) where
  toFun := rotate R
  invFun := rotate R⁻¹
  left_inv p := Subtype.ext (LinearMap.ext fun v => R.symm_apply_apply (p.val v))
  right_inv p := Subtype.ext (LinearMap.ext fun v => R.apply_symm_apply (p.val v))

theorem rotate_piece (T : Universal s t) (P : First d) (Y : First t) (Z R : First h)
    (p : Onto t h) : piece T P Y (R*Z*R⁻¹) (change R p) = piece T P Y Z p := by
  have he : Holds Y (R*Z*R⁻¹) (change R p).val ↔ Holds Y Z p.val := by
    change (∀ v, R (Z (R.symm (R (p.val v)))) = R (p.val (Y v))) ↔ _
    simp only [R.symm_apply_apply,R.injective.eq_iff,Holds]
  have ha : (model T p).Admits (model T (change R p)) (1,1,R) :=
    ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  have hs := score_transport ha P
  change score _ P = score _ (1*P*1⁻¹) at hs
  rw [one_mul,inv_one,mul_one] at hs
  rw [piece,piece,he,hs]

variable [Fintype (Onto t h)]

noncomputable def subtotal (T : Universal s t) (P : First d) (Y : First t) (Z : First h) :=
  ∑ p : Onto t h, piece T P Y Z p

theorem conj (T : Universal s t) (P : First d) (Y : First t) (Z W : First h)
    (hc : IsConj Z W) : subtotal T P Y Z = subtotal T P Y W := by
  obtain ⟨R,rfl⟩ := isConj_iff.mp hc
  rw [subtotal,subtotal,← Equiv.sum_comp (change R) (piece T P Y (R*Z*R⁻¹))]
  exact Finset.sum_congr rfl fun p _ => (rotate_piece T P Y Z R p).symm

theorem total [Fintype (First h)] (g : parent s) (hg : M.Good g.val Y) :
    (∑ Z : First h, subtotal M.T g.val Y Z) = parentScore h g * frames h h := by
  unfold subtotal
  rw [Finset.sum_comm,← multiplicity M.T g]
  exact Finset.sum_congr rfl fun p _ => partition M hg p

#print axioms total
#print axioms conj

end Gruppen2048.Binary.Third.Small.Inter
