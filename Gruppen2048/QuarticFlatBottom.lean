module

public import Gruppen2048.QuarticFlatChart

/-! The explicit two-axis lift in the central extension over a cubic label. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Bottom

open Third Third.Layers Third.Layers.Model FactorModel

open scoped commutatorElement

variable {d e : ℕ} (p : Fourth.Label d e 1 1) {r : Next p.1.1 1}

theorem decompose (x : Vec 2) : x = x 0 • ![1,0] + x 1 • ![0,1] := by
  funext i; fin_cases i <;> simp

theorem det_D (D : ActionData 2 2 1) (ha : ∀ x, D x x = 0) (hn : D ≠ 0) (x y : Vec 2) :
    D x y = fromField (det x y) := by
  let u : Vec 2 := ![1,0]
  let v : Vec 2 := ![0,1]
  have hs : D v u = D u v := by
    have hh := ha (u+v)
    rw [map_add D,LinearMap.add_apply,map_add,map_add,ha,ha,zero_add,add_zero] at hh
    exact add_left_cancel (hh.trans (twice (D u v)).symm)
  have he : toField (D u v) = 1 := by
    apply (scalar_cases _).resolve_left
    intro hz
    have hz' : D u v = 0 := toField_inj (hz.trans (map_zero toField).symm)
    have h0 : D u = 0 := by
      apply LinearMap.ext
      intro w
      rw [decompose w,map_add,map_smul,map_smul]
      change _ • D u u + _ • D u v = 0
      rw [ha,hz',smul_zero,smul_zero,zero_add]
    exact one_ne_zero (congrFun (plane_injective D ha hn (h0.trans (map_zero _).symm)) 0)
  apply toField_inj
  conv => lhs; rw [decompose x,decompose y]
  change toField (D (x 0 • u + x 1 • v) (y 0 • u + y 1 • v)) = _
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,ha,hs,
    smul_zero,add_zero,zero_add,he,toField_from,smul_eq_mul,mul_one,det]
  ring

abbrev law := p.1.1.law p.1.2

noncomputable def axis (z t : F) : Fourth.Label.GroupOf p :=
  ⟨Multiplicative.ofAdd (fromField t),lastElt (law p) (fromField z)⟩

theorem axis_inj {z t j k} (h : axis p z t = axis p j k) : z = j ∧ t = k := by
  have hh : lastElt (law p) (fromField z) = lastElt (law p) (fromField j) := congrArg (·.q) h
  exact ⟨congrArg toField (last_inj _ hh),congrArg (fun u : Fourth.Label.GroupOf p => toField u.k.toAdd) h⟩

theorem axis_zero (t) : axis p 0 t = inclusion p.2.property.1 (Multiplicative.ofAdd (fromField t)) := by
  simp only [axis,map_zero,lastElt,kernel_zero]
  rfl

theorem axis_add (hr : Reads p r) (ht : r.T = 0) (z t j k) :
    axis p z t * axis p j k = axis p (z+j) (t+k) := by
  have hf := p.2.property.1
  have he : p.2.val (lastElt (law p) (fromField z)) (lastElt (law p) (fromField j)) = 1 := by
    rcases scalar_cases z with rfl|rfl
    · simp only [map_zero,lastElt,kernel_zero,hf.one_left]
    rcases scalar_cases j with rfl|rfl
    · simp only [map_zero,lastElt,kernel_zero,hf.one_right]
    have h := hr.1 (fromField 1)
    rw [ht,LinearMap.zero_apply] at h
    exact Multiplicative.toAdd.injective h.symm
  apply FactorModel.Model.ext
  · rw [mul_k]
    simp only [axis,he,mul_one,map_add]
    rfl
  · rw [mul_q]
    simp only [axis,map_add,last_add]

theorem exchange_iff {G : Type} [Group G] {x y z : G} : x*y = z*(y*x) ↔ ⁅x,y⁆ = z := by
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul,mul_assoc]

theorem shift (hr : Reads p r) (ht : r.T = 0) (u : Fourth.Label.GroupOf p) (z t) :
    u * axis p z t = axis p z (t + r.character u.q.val.1 * z) * u := by
  have hh := bracket_eq p.2.property.1 (axis p z t) (fromField z) rfl u
  have hb : bracket p.2.val (fromField z) u.q =
      Multiplicative.ofAdd (fromField (r.character u.q.val.1 * z)) := by
    apply Multiplicative.toAdd.injective
    rw [← hr.2.1,r.scalar]
    apply toField_inj
    rw [map_smul,toField_from,smul_eq_mul]
    rfl
  rw [hb,← axis_zero] at hh
  have he := exchange_iff.mpr hh
  have h := congrArg (axis p 0 (r.character u.q.val.1 * z) * ·) he
  rw [← mul_assoc,← mul_assoc (axis p 0 _) (axis p 0 _),axis_add p hr ht,axis_add p hr ht,
    zero_add,zero_add,tensor_add_self,add_comm (_ * _)] at h
  have h0 : axis p 0 0 = 1 := by
    rw [axis_zero,map_zero]
    exact map_one _
  rw [h0,one_mul] at h
  exact h.symm

end Gruppen2048.Binary.Fourth.Flat.Bottom
