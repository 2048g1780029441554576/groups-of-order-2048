module

public import Gruppen2048.FlatReduction

/-! Eine elementare obere Schranke für die Zahl der effektiven
Konjugationen über den Bildern von w und z. -/

@[expose] public section

namespace Gruppen2048.Flat

open scoped commutatorElement
open Binary Chain PC

variable {G : Type} [Group G] {d n : ℕ}

private theorem from_br {g h x : G} (he : ⁅x,g⁻¹⁆ = ⁅x,h⁻¹⁆) : Commute (g*h⁻¹) x := by
  have hh := congrArg (fun a => a⁻¹ * x) he
  simp only [commutatorElement_def,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel] at hh
  change g*h⁻¹*x = x*(g*h⁻¹)
  have he' : g⁻¹*x*g = h⁻¹*x*h := by simpa [mul_assoc] using hh
  calc g*h⁻¹*x = g*(h⁻¹*x*h)*h⁻¹ := by group
       _ = _ := by rw [← he']; group

variable [Finite G]

theorem Frame.centralizes (p : Frame G n) (he : Nat.card (series G 1) = Nat.card (series G 2) * 4)
    {g : G} (hw : Commute g p.w) (hz : Commute g p.z) :
    g ∈ Subgroup.centralizer (p.core : Set G) := by
  have hr : Commute g p.r := by
    rw [r,commutatorElement_def]
    exact ((hw.mul_right hz).mul_right hw.inv_right).mul_right hz.inv_right
  apply Subgroup.mem_centralizer_iff.mpr
  intro u hu
  obtain ⟨v,hv⟩ := p.word_surjective he ⟨u,hu⟩
  have hh := congrArg Subtype.val hv
  change p.w^v.1.val * p.r^v.2.1.val * p.z^v.2.2.val = u at hh
  rw [← hh]
  exact (((hw.pow_right _).mul_right (hr.pow_right _)).mul_right (hz.pow_right _)).symm.eq

namespace Image

variable {p : Frame G n} (m : Image p d)

def raw (x : Vec m.j × series G 1) : G := x.2.val * m.lift x.1

theorem raw_zero (x : Vec m.j × series G 1) : p.toAxes.A (m.raw x)⁻¹ = 0 := by
  have h := p.toAxes.A_mul (m.raw x) (m.raw x)⁻¹
  rw [mul_inv_cancel,p.A_zero (one_mem _),raw,p.toAxes.A_mul,p.A_zero x.2.property,
    lift,m.normalized,zero_add,zero_add] at h
  exact h.symm

def key (x : Vec m.j × series G 1) : series G 1 × series G 3 :=
  (⟨⁅p.z,(m.raw x)⁻¹⁆,comm_mem _ _⟩,
   ⟨⁅p.w,(m.raw x)⁻¹⁆,bit_zero.mp (by
     rw [p.toAxes.action_zero p.hw p.aw,m.raw_zero,mul_zero])⟩)

theorem key_eq (he : Nat.card (series G 1) = Nat.card (series G 2) * 4)
    {x y : Vec m.j × series G 1} (h : m.key x = m.key y) :
    x.1 = y.1 ∧ x.2.val * y.2.val⁻¹ ∈ series G (n-1) := by
  have hc : m.raw x * (m.raw y)⁻¹ ∈ Subgroup.centralizer (p.core : Set G) :=
    p.centralizes he (from_br (congrArg (fun a => a.2.val) h))
      (from_br (congrArg (fun a => a.1.val) h))
  have hs : m.raw x * (m.raw y)⁻¹ ∈ p.silent :=
    (le_sup_right : Subgroup.centralizer (p.core : Set G) ≤ p.silent) hc
  have hx : x.2.val ∈ p.silent := (le_sup_left : series G 1 ≤ p.silent) x.2.property
  have hy : y.2.val ∈ p.silent := (le_sup_left : series G 1 ≤ p.silent) y.2.property
  rw [raw,raw,mul_inv_rev,← mul_assoc,p.silent.mul_mem_cancel_right (inv_mem hy),
    mul_assoc,p.silent.mul_mem_cancel_left hx] at hs
  obtain ⟨a,ha,hh⟩ := (p.same_lift m.chart (m.l x.1) (m.l y.1)).mp hs
  have hxy : x.1 = y.1 := m.separated a ha hh
  rw [raw,raw,hxy,mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at hc
  exact ⟨hxy,(p.central_iff he (p.core_le (mul_mem x.2.property (inv_mem y.2.property)))).mp
    (fun z hz => (Subgroup.mem_centralizer_iff.mp hc _ hz).symm)⟩

theorem raw_bound (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) :
    2^m.j ≤ Nat.card (series G 3) * 2 := by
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
  have hh := Nat.card_le_card_of_injective f hi
  simp only [A,B,Nat.card_prod,p.top_card,Third.carrier_card_vec] at hh
  rw [mul_comm (2^m.j),mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_left hh Nat.card_pos

theorem rank_bound (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) : m.j ≤ n-2 := by
  have := p.long
  have hh := m.raw_bound he
  rw [p.toTower.size (by decide : 2 ≤ 3) (by omega),← pow_succ,show n-3+1=n-2 by omega] at hh
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh

end Image
end Gruppen2048.Flat
