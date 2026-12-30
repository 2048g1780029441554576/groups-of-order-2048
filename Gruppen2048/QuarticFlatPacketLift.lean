module

public import Gruppen2048.QuarticFlatPacket

/-! Every admissible packet comes from a pattern. No additional cocycle condition is needed. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Packet

open Third Third.Pairing Base

variable {d : ℕ} {a : Base d 3} (u : Packet d)

theorem axis (hc : a.C = u.C) {l : Covec 3} {r : Vec 3} (hr : l r = 1)
    (ht : ∀ t, t r = 0 ↔ a.rowMap t ∈ u.lower) (v) (hv : a.C v = 0) :
    quad a.S v = 0 ∨ quad a.S v = r := by
  have hh (t : Covec 3) (hz : t r = 0) : t (quad a.S v) = 0 := by
    obtain ⟨w,_,hw⟩ := (ht t).mp hz
    rw [← a.row_eval,← hw,Scalar.pure,← hc,hv,zero_mul]
  have he : quad a.S v = l (quad a.S v) • r := by
    funext i
    have hu := hh (coordForm i - r i • l) (by
      rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hr,mul_one]; exact sub_self _)
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm (r i)] at hu
    exact sub_eq_zero.mp hu
  rcases scalar_cases (l (quad a.S v)) with h|h
  · exact Or.inl (he.trans (by rw [h,zero_smul]))
  exact Or.inr (he.trans (by rw [h,one_smul]))

theorem ext {v : Packet d} (hc : u.C = v.C) (hJ : u.J = v.J) (hq : u.q = v.q)
    (hp : u.p = v.p) (hs : u.s = v.s) (hn : u.n = v.n) : u = v := by
  cases u; cases v
  congr

theorem realize : ∃ (a : Base d 3) (b : Pattern a), b.packet = u := by
  obtain ⟨a,hc,ha⟩ := u.parent
  obtain ⟨l,m,r,hl,hm,hr,hs,ht⟩ := u.extract ha
  have h0 : r ≠ 0 := fun h => one_ne_zero (hr.symm.trans (by rw [h,map_zero]))
  obtain ⟨c,hc',hact,hrad,hdiag⟩ := Pattern.odd_form h0 m
  have hcr : c r r = u.s := by rw [hdiag,hs]; simp [Pattern.odd]
  have hall : a.Allowed l (c r r) u.n := by
    have hv (x) : l (quad a.S x) = Scalar.value u.q x := by rw [← a.row_eval,hl]
    simp only [Allowed,hcr,hc,hv]
    exact u.allowed
  let b : Pattern a := ⟨r,l,c,u.n,hr,hc',hact,hrad,u.axis hc hr ht,hall⟩
  have hlow : b.lower = u.lower := by
    apply le_antisymm
    · rintro _ ⟨t,h,rfl⟩
      exact (ht t).mp h
    · intro q hq
      have hh : q ∈ middleSpace a.S := by rw [ha]; exact Submodule.mem_sup_left hq
      rw [← a.row_space] at hh
      obtain ⟨t,rfl⟩ := hh
      exact ⟨t,(ht t).mpr hq,rfl⟩
  have hplane : b.plane = u.J := by
    rw [Pattern.plane,hlow,lower,← hc]
    exact Submodule.comap_map_eq_of_injective a.pure_inj _
  have href : b.refinement = m := by
    apply LinearMap.ext
    intro w
    change c w w + Pattern.odd r w = _
    rw [hdiag,add_assoc,tensor_add_self,add_zero]
  have hp : b.decoration = u.p := by rw [Pattern.decoration,href,hm]
  exact ⟨a,b,Packet.ext _ hc hplane hl hp hcr rfl⟩

end Gruppen2048.Binary.Fourth.Flat.Packet
