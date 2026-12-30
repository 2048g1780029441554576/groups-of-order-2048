module
public import Gruppen2048.FlatVAtlas

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open scoped BigOperators

def summ (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => summ f n + f n

theorem summ_eq (f : ℕ → ℕ) (n) : summ f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [summ]
  | succ n ih =>
    rw [summ,Fin.sum_univ_castSucc,ih];rfl

abbrev Pick (m : ℕ) := {a : Form // m.testBit a.val = true}

def mass (m : ℕ) := summ (fun i => if m.testBit i then 1 else 0) 64

theorem pick_card (m : ℕ) : Nat.card (Pick m) = mass m := by
  rw [mass,summ_eq,Nat.card_eq_fintype_card]
  simp [Pick,Fintype.card_subtype,Finset.sum_boole]

def atIndex (i : Index) := summ (fun n => mass (Tab.value (atlas i) n)) (grids i).size

abbrev Choices (i : Index) :=
  Σ n : Fin (grids i).size, Pick (Tab.value (atlas i) n.val)

theorem choices_card (i : Index) : Nat.card (Choices i) = atIndex i := by
  rw [Choices,Nat.card_sigma,atIndex,summ_eq]
  simp only [pick_card]

def indexAt (n : ℕ) : Index :=
  ⟨⟨3*(n%2)+4*(n/2%4),by omega⟩,n.testBit 3,n.testBit 4⟩

def rowOf (i : Index) : Fin 32 :=
  ⟨i.old.val/4*2 + i.old.val%2 + 8*i.rho.toNat + 16*i.eps.toNat,by
    have hu (v : Bool) : v.toNat ≤ 1 := by cases v <;> decide
    have := hu i.rho;have := hu i.eps;have := i.old.isLt;omega⟩

theorem index_active : ∀ k : Fin 32, Active (indexAt k.val) := by decide +kernel
theorem index_row : ∀ k : Fin 32, rowOf (indexAt k.val) = k := by decide +kernel

theorem row_index (i : Index) (hi : Active i) : indexAt (rowOf i).val = i := by
  revert hi
  obtain ⟨l,r,e⟩ := i
  fin_cases l <;> cases r <;> cases e <;> decide +kernel

abbrev Catalogue := Σ k : Fin 32, Choices (indexAt k.val)

theorem card_catalogue : Nat.card Catalogue = summ (fun n => atIndex (indexAt n)) 32 := by
  rw [Catalogue,Nat.card_sigma,summ_eq]
  simp only [choices_card]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem mass0 : atIndex ⟨0,false,false⟩ = 3393 := by decide +kernel
end Gruppen2048.Flat.V
