module
public import Gruppen2048.FlatLNewLift

/-! Die affine Änderung der Diagonale bei jedem Erzeugerwechsel. -/
@[expose] public section
namespace Gruppen2048.Flat.L

open Binary
variable {d : ℕ}

namespace Data
variable (a b : Data d) (m : Move) (y : Vec d)

def Moves : Prop :=
  enabled a.i m ∧
  b.i = dest a.i m ∧ b.t = image a.i m ∘ a.t ∧ a.t y = Y m ∧
  ∀ x, b.qval x = (a.qval (a.rearg y x) ^^ sh a.i m (a.t x))

variable [LayerFacts] [MoveFacts]
noncomputable def proj : a.M →* V d where
  toFun g := Multiplicative.ofAdd (g.v + if oddZ g.a then y else 0)
  map_one' := by
    change Multiplicative.ofAdd ((0 : Vec d) + if oddZ (1 : K a.i) then y else 0) = 1
    rw [o1]; simp
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    change (g*h).v + (if oddZ (g*h).a then y else 0) =
      (g.v + if oddZ g.a then y else 0) + (h.v + if oddZ h.a then y else 0)
    rw [Factor.Model.mul_v,a.odd_prod]
    cases oddZ g.a <;> cases oddZ h.a <;> simp
    · abel
    · abel
    · rw [add_add_add_comm,Third.twice,add_zero]


namespace Swap
variable {a m y} (s : Swap a m y (dest a.i m))

theorem ker : (a.proj y).ker = s.p.core := by
  ext g
  have hh : g ∈ s.p.core ↔ g*s.p.z ∈ series a.M 1 ∨ g ∈ series a.M 1 := by
    refine ⟨s.p.cosets,?_⟩
    rintro (h|h)
    · exact (s.p.core.mul_mem_cancel_right s.p.z_mem).mp (s.p.core_le h)
    exact s.p.core_le h
  rw [hh,s.hz,a.series_eq (by decide : 1 ≤ 1) (by decide),a.D_one,a.D_one,
    Factor.Model.mul_v,a.odd_prod,MonoidHom.mem_ker]
  change Multiplicative.ofAdd (g.v + if oddZ g.a then y else 0) = Multiplicative.ofAdd 0 ↔ _
  rw [Multiplicative.ofAdd.injective.eq_iff]
  simp only [newZ,(pair_good a.i m).2]
  cases oddZ g.a <;> simp

include s in
theorem new_model : ∃ b : Data d, a.Moves b m y ∧
    ∃ f : b.M ≃* a.M, f (b.j w) = a.j (W a.i m) ∧ f (b.j z) = a.newZ m y := by
  choose L hL using s.choose_s
  have h0 := (hL 0).1 rfl
  let c : Chart s.p.core d := ⟨a.proj y,s.ker,L,h0,by
    intro x
    change Multiplicative.ofAdd ((L x).v + if oddZ (L x).a then y else 0) = _
    simp [(hL x).2.1,(hL x).2.2.1]⟩
  let t := image a.i m ∘ a.t
  let r := s.c.place c (t := t) (fun x => (hL x).2.2.2.1)
  obtain ⟨_,_,_,_,_,hi,ha⟩ := (MoveFacts.verified _ _).2 s.ok
  have ht : LabelsOk (dest a.i m) t := by
    refine ⟨by simp [t,a.ht.zero,hi],?_,fun x => (ha _ (a.ht.bound x)).1⟩
    intro x y
    simp only [t,Function.comp_apply,a.ht.plus]
    exact (ha _ (a.ht.bound x)).2.2.2 _ (a.ht.bound y)
  have mark : ∃ x, bval (dest a.i m) (t x) = true := by
    obtain ⟨x,hx⟩ := a.mark
    exact ⟨x,(ha _ (a.ht.bound x)).2.1.trans hx⟩
  obtain ⟨q,hq⟩ := (factor ht).complete (centerBit _) r.factor
  let b : Data d := ⟨dest a.i m,t,ht,mark,q⟩
  have he (x) : b.fac.f x x = r.factor.f x x := b.fac.diagonal
    r.factor (centerBit _) hq x
  obtain ⟨f,hf,_⟩ := hq
  refine ⟨b,⟨s.ok,rfl,rfl,s.hy,fun x => ?_⟩,f.trans r.iso,?_,?_⟩
  · have hh := r.eq x x
    rw [Third.twice,r.zero,mul_one] at hh
    change L x * L x = s.c.map (r.factor.f x x) at hh
    rw [← he,b.fac_eq] at hh
    exact alter_inj (corr (dest a.i m) (t x) (t x)) (s.c.inj
      (hh.symm.trans (hL x).2.2.2.2))
  · change r.iso (f ((factor ht |>.family (centerBit _) q).base w)) = _
    rw [hf]
    change s.c.map w * L 0 = _
    rw [h0,mul_one,s.c.map_w,s.hw]
  · change r.iso (f ((factor ht |>.family (centerBit _) q).base z)) = _
    rw [hf]
    change s.c.map z * L 0 = _
    rw [h0,mul_one,s.c.map_z,s.hz]

end Swap

theorem perform (hy : a.t y = Y m) (hc : cval a.i (Y m) = false) : ∃ b : Data d, a.Moves b m y ∧
    ∃ f : b.M ≃* a.M, f (b.j w) = a.j (W a.i m) ∧ f (b.j z) = a.newZ m y := by
  obtain ⟨s⟩ := a.swap m y hy ⟨hy ▸ a.ht.bound y,hc⟩
  exact s.new_model

end Data
end Gruppen2048.Flat.L
