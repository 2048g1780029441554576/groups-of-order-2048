module

public import Gruppen2048.CubicWideQuotient

/-! Test whether a change of the active coordinates preserves a plane,
and read the induced inverse change on the two-dimensional quotient. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Two

open Pairing Three

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def markers : Fin 6 → Fin 7 → ℕ :=
  ![![0,0,0,0,0,0,0], ![0,6,6,6,6,1,1], ![6,6,0,2,6,6,2],
    ![6,6,6,6,6,6,4], ![6,6,6,6,6,6,3], ![6,0,6,6,5,6,5]]

theorem stable (k : Fin 6) (i : Fin 7) (hm : markers k i < 6) (v : Vec 3) :
    Three.middle ⟨_,hm⟩ (cut i v) = cut i (Three.last k v) := by
  have hc : ∀ (i : Fin 7) (x : Fin 8) l,
      cut i (unpack 3 x) l = unpack 2 (applyBits (projCols i) x) l := by decide +kernel
  have ht : ∀ (k : Fin 6) (i : Fin 7) (x : Fin 8) l, markers k i < 6 →
      unpack 2 (applyBits (qcols ⟨markers k i % 6,Nat.mod_lt _ (by decide)⟩)
        (applyBits (projCols i) x)) l = cut i (unpack 3 (applyBits (zcols k) x)) l := by
    decide +kernel
  obtain ⟨x,hx⟩ := (unpack_bijective 3).surjective v
  change unpack 3 x.val = v at hx
  rw [← hx,funext (hc i x),← (encQ _).apply,← (encZ _).apply]
  funext l
  have he := ht k i x l hm
  simp only [Nat.mod_eq_of_lt hm] at he
  exact he

theorem unstable (k : Fin 6) (i : Fin 7) (hm : ¬markers k i < 6) :
    cut i (Three.last k (unpack 3 (i.val+1))) ≠ 0 := by
  have hc : ∀ (k : Fin 6) (i : Fin 7), ¬markers k i < 6 →
      ∃ l, cut i (unpack 3 (applyBits (zcols k) (i.val+1))) l ≠ 0 := by decide +kernel
  rw [← (encZ _).apply]
  obtain ⟨l,hl⟩ := hc k i hm
  exact fun h => hl (congrFun h l)

variable {d : ℕ} {s : Family d 2} (R : Shared s) (P : First d) (k : Fin 6)
  (hl : ∀ x, R.l (P x) = R.l x) (hw : ∀ x, R.w (P x) = Three.middle k (R.w x))

include hl hw

theorem accepts (i : Fin 7) (hm : markers k i < 6) :
    (slice R i).Admits (slice R i) (P⁻¹,(Three.middle k)⁻¹,Three.middle ⟨_,hm⟩) := by
  have ha := Three.admits R P (Three.middle k) (Three.last k) hl hw (prodZ k)
  refine ⟨ha.quad_eq,?_,?_⟩
  · intro w
    exact (stable k i hm _).trans (congrArg (cut i) (ha.square_eq w))
  · intro x w
    exact (stable k i hm _).trans (congrArg (cut i) (ha.action_eq x w))

theorem rejects (i : Fin 7) (hm : ¬markers k i < 6) : score (slice R i) P = 0 := by
  apply score_zero
  rintro ⟨g,hg⟩
  have ha := Three.admits R P (Three.middle k) (Three.last k) hl hw (prodZ k)
  let Z := (g⁻¹).val.2.2
  have hP : (g⁻¹).val.1 = P⁻¹ := congrArg Inv.inv hg
  have hb : (slice R i).Admits (slice R i) ((g⁻¹).val.1,(g⁻¹).val.2.1,Z) := (g⁻¹).property
  rw [hP] at hb
  have hQ := middle_match_unique s s P⁻¹ _ _ hb.quad_eq ha.quad_eq
  change (g⁻¹).val.2.1 = (Three.middle k)⁻¹ at hQ
  rw [hQ] at hb
  have he : Z.toLinearMap.comp (cut i) = (cut i).comp (Three.last k).toLinearMap := by
    apply solve_values_ext (full R)
    · intro w
      exact (hb.square_eq w).trans (congrArg (cut i) (ha.square_eq w).symm)
    · intro x w
      exact (hb.action_eq x w).trans (congrArg (cut i) (ha.action_eq x w).symm)
  apply unstable k i hm
  have hh := LinearMap.congr_fun he (unpack 3 (i.val+1))
  rw [LinearMap.comp_apply,cut_zero,map_zero] at hh
  exact hh.symm

#print axioms rejects

end Gruppen2048.Binary.Third.Wide.Two
