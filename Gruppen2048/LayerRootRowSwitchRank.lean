module

public import Gruppen2048.LayerRootRowSwitchWords
public import Gruppen2048.LayerSwitchFlags

/-! The rank of the four packed rows is the actual dimension of the tensor core. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Pairing Third.Support Orb Switch

variable {h : ℕ} (A : Datum 3 4 h)

def inject : Vec h →ₗ[F] solveSpace A.s := (solveMap A.ok).comp (formMap h)

theorem injective : Function.Injective (inject A) :=
  (solveMap_injective A.ok A.full).comp formMap_injective

theorem row_of_unit (f : Vec h →ₗ[F] Vec 1) (v : Vec h)
    (he : ∀ i, f (unit i) 0 = v i) : Tensor.row A f = inject A v := by
  have hh : (LinearMap.proj 0).comp f = formMap h v := by
    apply lift_hom_ext
    intro i
    rw [← Interval.unit_single_id,formMap_unit]
    exact he i
  exact congrArg (solveMap A.ok) hh

def layout (h : ℕ) :=
  (∀ i : Fin h, ∃ k : Fin (rays h).length,
    k.val = 3*h+i.val ∧ (rays h).get k = (2^i.val,0,0)) ∧
  ∀ (j : Fin 3) (i : Fin h), ∃ k : Fin (rays h).length,
    k.val = j.val*h+i.val ∧ (rays h).get k = (0,2^j.val,2^i.val)

theorem layout6 : layout 6 := by unfold layout; decide +kernel
theorem layout7 : layout 7 := by unfold layout; decide +kernel
theorem layout8 : layout 8 := by unfold layout; decide +kernel

def block (h z j : ℕ) := z >>> (j*h)

theorem entry {n : ℕ} (z j : ℕ) (i : Fin h) (k : Fin n) (hk : k.val = j*h+i.val) :
    unpack n z k = unpack h (block h z j) i := by
  simp only [unpack,block,Nat.testBit_shiftRight,hk]

variable {A} {r : Next A 1} {z : ℕ}

theorem square (hl : layout h) (he : code A (member A r) = unpack (rays h).length z) :
    (Tensor.ofNext A r).t = inject A (unpack h (block h z 3)) := by
  apply row_of_unit
  intro i
  obtain ⟨k,hk,hv⟩ := hl.1 i
  have hh := (congrFun he k).trans (entry z 3 i k hk)
  change bit (r.T,r.C) ((rays h).get k) = _ at hh
  simpa only [hv,bit,pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0),ite_false,
    deltaWords_unpack_pow] using hh

theorem action (hl : layout h) (he : code A (member A r) = unpack (rays h).length z)
    (j : Fin 3) : (Tensor.ofNext A r).c (unit j) = inject A (unpack h (block h z j.val)) := by
  apply row_of_unit
  intro i
  obtain ⟨k,hk,hv⟩ := hl.2 j i
  have hh := (congrFun he k).trans (entry z j.val i k hk)
  change bit (r.T,r.C) ((rays h).get k) = _ at hh
  simpa only [hv,bit,ite_true,deltaWords_unpack_pow] using hh

def blocks (h z : ℕ) := block h z 3 :: (List.finRange 3).map fun i => block h z i.val

theorem core (hl : layout h) (he : code A (member A r) = unpack (rays h).length z) :
    (Tensor.ofNext A r).core =
      (Submodule.span F (Pairing.values h (blocks h z))).map (inject A) := by
  apply le_antisymm
  · rw [Tensor.core_le,square hl he]
    constructor
    · exact ⟨_,Submodule.subset_span ⟨_,List.mem_cons_self,rfl⟩,rfl⟩
    · intro v
      rw [← vec_units v,map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul,action hl he i]
      apply Submodule.smul_mem
      exact ⟨_,Submodule.subset_span ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨i,List.mem_finRange i,rfl⟩),rfl⟩,rfl⟩
  · rw [Submodule.map_le_iff_le_comap,Submodule.span_le]
    have hm := (Tensor.core_le (Tensor.ofNext A r) _).mp le_rfl
    rintro _ ⟨w,hw,rfl⟩
    change inject A (unpack h w) ∈ (Tensor.ofNext A r).core
    rcases List.mem_cons.mp hw with rfl|hw
    · rw [← square hl he]
      exact hm.1
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
      rw [← action hl he i]
      exact hm.2 _

theorem rank (hl : layout h) (he : code A (member A r) = unpack (rays h).length z) :
    Module.finrank F (Tensor.ofNext A r).core = boundedRank h (blocks h z) := by
  rw [core hl he,boundedRank_eq]
  exact (Submodule.equivMapOfInjective _ (injective A) _).finrank_eq.symm

#print axioms layout6
#print axioms layout7
#print axioms layout8
#print axioms core
#print axioms rank

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
