module

public import Gruppen2048.QuarticFlatIncFree

/-! Shifting a radical mark by the fixed character preserves both contributions. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {d m : ℕ} {P : BasisChange d} {g : List ℕ} {ps : Places}
    {C n : Covec d}

open scoped Classical

noncomputable def contribution (P : BasisChange d) (C n : Covec d) :=
  if Blank C n then large P C + high P C n else middle P C n + high P C n

theorem plane_total (c : Character P) (t : Mark P c.val) :
    tally (fun J : Plane (drift P) => upperSum c t J + lowerSum c t J) =
      contribution P c.val t.val * 4 := by
  rw [tally_add,upper_total,contribution]
  split
  next h => rw [free_total c t h,add_mul,add_comm]
  next h => rw [lower_total c t h,add_mul,add_comm]

theorem lines_le (C n : Covec d) : lines C (n+C) ≤ lines C n := by
  apply sup_le le_sup_left
  rintro _ ⟨m,rfl⟩
  have he : lineLinear (n+C) m = lineLinear n m + pureLinear C m := by
    rw [lineLinear_apply,lineLinear_apply,lineForm,lineForm,pureLinear_apply,productCol_add,add_assoc]
  rw [he]
  exact Submodule.add_mem _ (Submodule.mem_sup_right ⟨m,rfl⟩)
    (Submodule.mem_sup_left ⟨m,rfl⟩)

theorem lines_add (C n : Covec d) : lines C (n+C) = lines C n := by
  apply le_antisymm (lines_le C n)
  have h := lines_le C (n+C)
  rwa [add_assoc,lineMap_double,add_zero] at h

theorem products_le (P : BasisChange d) (C n : Covec d) :
    space P C ⊔ products (n+C) ≤ space P C ⊔ products n := by
  apply sup_le le_sup_left
  rintro _ ⟨m,rfl⟩
  rw [pureLinear_apply,productCol_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_right ⟨m,rfl⟩)
    (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨m,rfl⟩))

theorem products_add (P : BasisChange d) (C n : Covec d) :
    space P C ⊔ products (n+C) = space P C ⊔ products n := by
  apply le_antisymm (products_le P C n)
  have h := products_le P C (n+C)
  rwa [add_assoc,lineMap_double,add_zero] at h

theorem blank_add (C n : Covec d) : Blank C (n+C) ↔ Blank C n := by
  constructor <;> intro h v hv <;> simpa only [LinearMap.add_apply,hv,add_zero] using h v hv

theorem contribution_add (P : BasisChange d) (C n : Covec d) :
    contribution P C (n+C) = contribution P C n := by
  simp only [contribution,blank_add,high,nulls_res,lines_add,middle,products_add]

def turn (t : Mark P C) (h : pullForm P C = C) : Mark P C := by
  refine ⟨t.val+C,?_⟩
  have ha : pullForm P (t.val+C) = pullForm P t.val + pullForm P C :=
    map_add (Code.pulled P) _ _
  rw [ha,h]
  exact t.property.imp (fun e => by rw [e]) (fun e => by rw [e])

theorem turn_turn (t : Mark P C) (h : pullForm P C = C) : turn (turn t h) h = t := by
  apply Subtype.ext
  change t.val+C+C = t.val
  rw [add_assoc,lineMap_double,add_zero]

end Gruppen2048.Binary.Fourth.Flat.Incidence
