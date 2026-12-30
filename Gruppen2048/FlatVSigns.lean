module
public import Gruppen2048.FlatVLayers
public import Gruppen2048.FlatVFilter

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {i : Index}

def bitHom {G : Type} [Group G] (f : G → Bool) (ho : f 1 = false)
    (hm : ∀ a b, f (a*b) = (f a ^^ f b)) : G →* Multiplicative F where
  toFun x := Multiplicative.ofAdd (fi (f x))
  map_one' := by rw [ho];rfl
  map_mul' x y := by
    rw [hm]
    change _ = Multiplicative.ofAdd (fi (f x) + fi (f y))
    cases f x <;> cases f y <;> decide +kernel


theorem bits_false {G : Type} [Group G] {f : G → Bool} {ho hm} {x : G} :
    bitHom f ho hm x = 1 ↔ f x = false := by
  change Multiplicative.ofAdd (fi (f x)) = (1 : Multiplicative F) ↔ _
  cases f x <;> decide +kernel

theorem floor_bits (a : i.N) (ha : a ∈ i.floor 2) :
    Index.mark a = false ∧ a.flag = false := by
  obtain ⟨k,hk,rfl⟩ := ha
  have he : ∀ l, ∀ k : K l, 2 ≤ dep k → k.x.val.testBit 0 = false := by decide +kernel
  exact ⟨he _ k hk,rfl⟩

theorem u_invariant {s : Step i.N} (h : Quiet s.α i.phi (i.floor 2))
    (u : i.N →* Multiplicative F) (hu : ∀ a ∈ i.floor 2, u a = 1)
    (hz : u (s.α i.Z * i.Z⁻¹) = 1) (a : i.N) : u (s.α a) = u a := by
  have ht (x : i.N) (hx : x ∈ i.phi) : u (s.α x) = u x := by
    have hh := hu _ (h _ hx)
    rwa [map_mul,map_inv,mul_inv_eq_one] at hh
  by_cases ha : Index.odd a = false
  · exact ht a ha
  have hZ : Index.odd i.Z = true := by
    have ho : ∀ l, oddZ (z : K l) = true := by decide +kernel
    exact ho i.old
  have hh := ht (a*i.Z) (by
    change Index.odd _ = false
    rw [Index.odd_mulN,hZ,Bool.eq_true_of_not_eq_false ha];rfl)
  rw [map_mul,map_inv,mul_inv_eq_one] at hz
  rwa [map_mul,map_mul,map_mul,hz,mul_left_inj] at hh

theorem char_kills {G : Type} [Group G] (u : G →* Multiplicative F) :
    series G 1 ≤ u.ker := by
  apply (generated _).mpr
  constructor
  · intro a;rw [MonoidHom.mem_ker,sq,map_mul]
    change Multiplicative.ofAdd ((u a.val).toAdd + (u a.val).toAdd) = 1
    rcases casesF (u a.val).toAdd with h|h <;> rw [h] <;> decide +kernel
  intro a g
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_def]
  simp [mul_comm,mul_left_comm,mul_assoc]
end Gruppen2048.Flat.V
