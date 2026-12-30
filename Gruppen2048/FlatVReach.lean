module
public import Gruppen2048.FlatVLayers

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle

variable {G : Type} [Group G] {i : Index}

def headBit {l : I} (a : K l) := a.x.val.testBit 0

theorem phi_word : ∀ l, ∀ k : K l, 1 ≤ dep k →
    k = (if headBit k then w else 1) * (w^2)^((k.x.val/2)%4) *
        r^((k.x.val/8)%4) * (z^2)^(k.x.val/64) := by decide +kernel

theorem origin (j : i.N →* G) (k : i.N) (hk : k ∈ i.phi) :
    (j k ∈ series G 1 ↔
      (if Index.mark k then j i.b else 1)*(if k.flag then j i.H else 1) ∈ series G 1) := by
  obtain ⟨x,e⟩ := k
  let f := j.comp i.step.inc
  have hw := phi_word _ x (Index.phi_mem.mp hk)
  have he : j ⟨x,e⟩ = f x * (if e then j i.H else 1) := by
    rw [← i.step.form,map_mul,apply_ite j,map_one];rfl
  change _ ↔ (if headBit x then f w else 1) * (if e then j i.H else 1) ∈ _
  rw [he]
  have hs : f x = (if headBit x then f w else 1) *
      ((f w^2)^((x.x.val/2)%4) * f r^((x.x.val/8)%4) * (f z^2)^(x.x.val/64)) := by
    conv => lhs;rw [hw]
    rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,map_pow,apply_ite f,map_one]
    simp only [mul_assoc]
  have hc : f r ∈ series G 1 := by rw [r_eq,map_commutatorElement];exact comm_mem _ _
  rw [hs,mul_assoc]
  generalize (if e then j i.H else 1) = y
  have sh {a c : G} (hc : c ∈ series G 1) :
      a * (c*y) ∈ series G 1 ↔ a*y ∈ series G 1 := by
    have hh := (inferInstance : (series G 1).Normal).conj_mem _ hc y⁻¹
    rw [inv_inv] at hh
    rw [show a*(c*y) = a*y*(y⁻¹*c*y) by group,Subgroup.mul_mem_cancel_right _ hh]
  exact sh (mul_mem (mul_mem (pow_mem (Binary.sq_mem _) _) (pow_mem hc _))
    (pow_mem (Binary.sq_mem _) _))

def chain (l : I) : ℕ → K l
  | 0 => w
  | n+1 => ⁅chain l n,z⁆

theorem chain_step : ∀ l, ∀ n : Fin 6, 2 ≤ n.val → ∀ k : K l, dep k = n.val →
    n.val+1 ≤ dep (k * chain l (n.val-1)) := by decide +kernel

theorem all_floor (j : i.N →* G) (hb : j i.b ∈ series G 1) (n : ℕ)
    (hn : 2 ≤ n) (hl : n ≤ 6) : i.floor n ≤ (series G n).comap j := by
  let f := j.comp i.step.inc
  have hc (m : ℕ) : f (chain i.old m) ∈ series G (m+1) := by
    induction m with
    | zero => exact hb
    | succ m ih => rw [chain,map_commutatorElement];exact br_mem ih _
  rintro _ ⟨k,hk,rfl⟩
  have hh := (memH hl).mp hk
  change f k ∈ series G n
  clear hk
  revert hn k
  refine Nat.decreasingInduction (motive := fun m _ => 2 ≤ m → ∀ k : K i.old,
    m ≤ dep k → f k ∈ series G m) ?_ ?_ hl
  · intro n he ih hn k hh
    have u (a : K i.old) (h : n+1 ≤ dep a) : f a ∈ series G n :=
      series_antitone (Nat.le_succ n) (ih (by omega) a h)
    by_cases h : n+1 ≤ dep k
    · exact u k h
    have h' := chain_step i.old ⟨n,by omega⟩ hn k (show dep k = n by omega)
    have ht := hc (n-1)
    rw [show n-1+1=n by omega] at ht
    apply (Subgroup.mul_mem_cancel_right _ ht).mp
    rw [← map_mul]
    exact u _ h'
  intro _ k hh
  rw [dep_last _ _ hh,map_one]
  exact one_mem _
end Gruppen2048.Flat.V
