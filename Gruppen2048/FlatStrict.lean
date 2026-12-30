module

public import Gruppen2048.FlatBound

/-! Ein einziges verbotenes Paar von Konjugationsbildern verbessert
die Rangschranke um eins. -/

@[expose] public section

namespace Gruppen2048.Flat.Image

open scoped commutatorElement
open Binary Chain PC

variable {G : Type} [Group G] [Finite G] {d n : ℕ} {p : Frame G n} (m : Image p d)

theorem saturated (he : Nat.card (series G 1) = Nat.card (series G 2) * 4)
    (hj : m.j = n-2) : Function.Surjective m.key := by
  classical
  let A := Vec m.j × series G 1
  let B := series G 1 × series G 3
  let rep : B → A := Function.invFun m.key
  have hr (x : A) : m.key (rep (m.key x)) = m.key x := Function.invFun_eq ⟨x,rfl⟩
  let f : A → B × series G (n-1) := fun x =>
    (m.key x,⟨_,(m.key_eq he (hr x).symm).2⟩)
  have hi : Function.Injective f := by
    intro x y h
    have hh : m.key x = m.key y := congrArg Prod.fst h
    have ht := congrArg (fun z => z.2.val) h
    change x.2.val * (rep (m.key x)).2.val⁻¹ = y.2.val * (rep (m.key y)).2.val⁻¹ at ht
    rw [hh] at ht
    exact Prod.ext (m.key_eq he hh).1 (Subtype.ext (mul_right_cancel ht))
  have := p.long
  have hb : Function.Bijective f := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨hi,?_⟩
    simp only [A,B,Nat.card_prod,p.top_card,Third.carrier_card_vec,hj]
    rw [mul_comm (2^(n-2)),mul_assoc,p.toTower.size (by decide : 2 ≤ 3) (by omega),
      ← pow_succ,show n-3+1=n-2 by omega]
  intro y
  obtain ⟨x,hx⟩ := hb.surjective (y,1)
  exact ⟨x,congrArg Prod.fst hx⟩

private theorem from_key {x g a : G} (h : ⁅x,g⁆ = a⁻¹) : g*x*g⁻¹ = a*x := by
  have hh : ⁅g,x⁆ = a := by rw [← commutatorElement_inv,h,inv_inv]
  rw [← hh,commutatorElement_def]
  group

theorem strict (he : Nat.card (series G 1) = Nat.card (series G 2) * 4)
    {a v : G} (ha : a ∈ series G 1) (hv : v ∈ series G 3)
    (bad : ∀ g : G, g*p.z*g⁻¹ = a*p.z → g*p.w*g⁻¹ = v*p.w → False) : m.j ≤ n-3 := by
  by_contra! h
  have := m.rank_bound he
  have := p.long
  obtain ⟨x,hx⟩ := m.saturated he (by omega) (⟨_,inv_mem ha⟩,⟨_,inv_mem hv⟩)
  exact bad (m.raw x)⁻¹ (from_key (congrArg (fun z => z.1.val) hx))
    (from_key (congrArg (fun z => z.2.val) hx))

end Gruppen2048.Flat.Image
