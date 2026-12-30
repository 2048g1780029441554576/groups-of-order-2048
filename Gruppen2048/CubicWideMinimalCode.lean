module

public import Gruppen2048.CubicWideSupportCover
public import Gruppen2048.CubicSupportEval

/-! A rank test on two scalar solutions certifies that their common
kernel is trivial. The transposed tables work for rectangular maps. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Minimal

open Pairing Support Three

variable {d r k : ℕ} {s : Family d r}

theorem form_table {Y : Vec r →ₗ[F] Vec k} {yc : List ℕ} (hY : Table1 Y yc) (w : ℕ) :
    (Support.form k w).comp Y = Support.form r (applyBits (transpose k yc) w) := by
  apply lift_hom_ext
  intro j
  rw [← Interval.unit_single_id,LinearMap.comp_apply,form_unit,hY.eq]
  rw [unpack_applyBits (n := k) (by simp [transpose])]
  conv_lhs => rw [← vec_units (unpack k yc[j.val]!),map_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val < (List.range k).length := by simp
  rw [map_smul,form_unit,Pi.smul_apply,transpose,map_bang _ hi,
    show (List.range k)[i.val]! = i.val by simp,row_bit hY.len]
  exact mul_comm _ _

def dualTables (k : ℕ) (D : Codes) := (D.ss :: D.bs).map (transpose k)

def rowsAt (L : List (List ℕ)) (x : ℕ) := L.map fun cs => applyBits cs x

def test (r : ℕ) (L : List (List ℕ)) (p : ℕ × ℕ) :=
  Nat.beq (boundedRank r (rowsAt L p.1 ++ rowsAt L p.2)) r

theorem of_rows (v : Vec r) (xs : List ℕ) (hr : boundedRank r xs = r)
    (hz : ∀ x ∈ xs, Support.form r x v = 0) : v = 0 := by
  have ht : Submodule.span F (values r xs) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← boundedRank_eq,hr,Interval.finrank_vec_frames]
  have hl : Submodule.span F (values r xs) ≤ LinearMap.ker (formMap r v) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    change formMap r v (unpack r x) = 0
    rw [formMap_apply]
    have hh := hz x hx
    rw [Support.form,formMap_apply] at hh
    simpa only [mul_comm] using hh
  rw [ht] at hl
  funext i
  rw [← formMap_unit v i]
  exact hl Submodule.mem_top

variable {D : Codes} (T : Universal s k) (hS : Table1 T.S D.ss) (hB : Table2 T.B D.bs)

include hS hB in
theorem test_sound {p : ℕ × ℕ} (hp : p ∈ planeList k)
    (ht : test r (dualTables k D) p = true) : Minimal (T.model hp) := by
  rw [minimal_iff]
  intro v hs hb
  refine of_rows v _ (Nat.beq_eq.mp ht) ?_
  have hh (j : Fin 2) (a : ℕ) (hj : ∀ y, Universal.quot k p y j = Support.form k a y) :
      ∀ x ∈ rowsAt (dualTables k D) a, Support.form r x v = 0 := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hl
    rcases List.mem_cons.mp hc with he | he
    · subst c
      rw [← form_table hS,LinearMap.comp_apply,← hj]
      exact congrFun hs j
    · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
      let u : Fin d := ⟨i,lt_of_lt_of_eq hi hB.len⟩
      rw [← getElem!_pos D.bs i hi,← form_table (hB.right u),LinearMap.comp_apply,← hj]
      exact congrFun (hb u) j
  intro x hx
  exact (List.mem_append.mp hx).elim (hh 0 p.1 (fun _ => rfl) x) (hh 1 p.2 (fun _ => rfl) x)

#print axioms test_sound

end Gruppen2048.Binary.Third.Wide.Minimal
