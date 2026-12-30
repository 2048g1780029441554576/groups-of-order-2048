module

public import Gruppen2048.LayerSymmetric

/-! Hat die erste Quadratform keine Polaranteile und ist T invertierbar
bei C=0, dann entfernt J genau die linearen Diagonalen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {d e k : ℕ}

def lines (d k : ℕ) : (Vec d →ₗ[F] Vec k) →ₗ[F] (Pair d → Vec k) where
  toFun l p := if p.val.1 = p.val.2 then l (unit p.val.1) else 0
  map_add' u v := by funext p; split <;> simp_all
  map_smul' c u := by funext p; split <;> simp_all

theorem lines_diag (l : Vec d →ₗ[F] Vec k) : diag (lines d k l) = l := by
  have he : lines d k l = columns l := by
    funext p
    simp [lines,columns,pol,add_sub_cancel_left]
  rw [he]
  apply reconstruct _ (map_zero _)
  intros
  simp [pol,add_sub_cancel_left]

theorem lines_inj : Function.Injective (lines d k) := by
  intro l m he
  exact LinearMap.ext (congrFun ((lines_diag l).symm.trans ((congrArg diag he).trans (lines_diag m))))

theorem lines_iff (p : Pair d → Vec k) :
    p ∈ LinearMap.range (lines d k) ↔ ∀ x y, bil p x y = bil p y x := by
  constructor
  · rintro ⟨l,rfl⟩ x y
    unfold bil
    apply Finset.sum_congr rfl
    intro q _
    simp only [lines,LinearMap.coe_mk,AddHom.coe_mk]
    split
    · rename_i h
      rw [h,mul_comm]
    · simp
  · intro hs
    have ha (x y) : diag p (x+y) = diag p x + diag p y := by
      have hh := pol_diag p x y
      rw [hs x y,twice,pol,sub_sub,sub_eq_zero] at hh
      exact hh
    let l : Vec d →ₗ[F] Vec k := {
      toFun := diag p
      map_add' := ha
      map_smul' := descend_smul (diag p) (by simp [diag,bil]) }
    exact ⟨l,diag_injective (lines_diag l)⟩

theorem lines_test (p : Pair d → Vec k) :
    p ∈ LinearMap.range (lines d k) ↔ ∀ (i j : Fin d), i < j →
      pol (diag p) (unit i) (unit j) = 0 := by
  constructor
  · rintro ⟨l,rfl⟩ i j _
    simp [lines_diag,pol,add_sub_cancel_left]
  · intro he
    rw [lines_iff]
    intro x y
    unfold bil
    apply Finset.sum_congr rfl
    rintro ⟨⟨i,j⟩,h⟩ _
    change (x i * y j) • _ = (y i * x j) • _
    change i ≤ j at h
    rcases h.eq_or_lt with rfl|h'
    · rw [mul_comm]
    · have hp : p ⟨(i,j),h⟩ = 0 := by
        simpa only [← columns_lt (diag p) i j h',columns_diag] using he i j h'
      rw [hp,smul_zero,smul_zero]

variable {s : Family d e} {T : Vec k →ₗ[F] Vec k} {C : ActionData d k k}

theorem lines_J (hq : ∀ x y, quad s (x+y) = quad s x + quad s y)
    (ht : ∀ z, T z = z) (hc : C = 0) : J s 1 T C = LinearMap.range (lines d k) := by
  ext p
  rw [mem_J]
  constructor
  · rintro ⟨l,m,hl⟩
    have he (x) : diag p x = m (quad s x) - l x := by
      rw [eq_sub_iff_add_eq]
      simpa only [hc,ht,LinearMap.zero_apply,add_zero] using! hl x
    rw [lines_test]
    intros i j _
    rw [pol,he,he,he,hq,map_add,map_add]
    abel
  · rintro ⟨l,rfl⟩
    exact ⟨l,0,fun x => by
      rw [lines_diag,ht,hc]
      change l x + (l x + 0) = 0
      rw [add_zero,twice]⟩

theorem lines_dim :
    Module.finrank F ((Pair d → Vec k) ⧸ LinearMap.range (lines d k)) + d*k =
      Fintype.card (Pair d) * k := by
  have he := Submodule.finrank_quotient_add_finrank (LinearMap.range (lines d k))
  rw [LinearMap.finrank_range_of_inj lines_inj,Module.finrank_linearMap] at he
  simpa [Module.finrank_pi_fintype] using he

#print axioms lines_J
#print axioms lines_dim

end Gruppen2048.Binary.Fourth.Layer
