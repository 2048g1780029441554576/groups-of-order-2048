module
public import Gruppen2048.FlatSGauss

/-! Jeder Parametersatz hat nach einem Basiswechsel die Standardmarke. -/
@[expose] public section
namespace Gruppen2048.Flat.S

open Binary
abbrev Form := Factor.Coeff 5

def valQ (q : Form) (x : X) := bool (Factor.level q x x)

theorem pull_Q (q : Form) (L : Lin5) : ∃ r : Form, ∀ x, valQ r x = valQ q (L x) := by
  let f (x : X) := diag q (L x)
  have he : diag (columns f) = f := by
    apply reconstruct
    · simp [f,diag,bil]
    intro x y z
    simpa only [pol,f,map_add] using pol_diag_add q (L x) (L y) (L z)
  refine ⟨columns f,fun x => ?_⟩
  change bool (Third.toField (diag (columns f) x)) = bool (Third.toField (f x))
  rw [he]

namespace Row
variable {c : Row} {a : Data 5}

theorem plus_coords : ∀ c t s, has c t = true → has c s = true →
    u0 c (add t s) = (u0 c t ^^ u0 c s) ∧ u1 c (add t s) = (u1 c t ^^ u1 c s) := by
  decide +kernel

theorem dual_of {f : X → Bool} (h : ∀ x y, f (x+y) = (f x ^^ f y)) :
    ∃ l : Dual, ∀ x, bool (l x) = f x := by
  have hz : f 0 = false := by simpa using h 0 0
  let l : Dual := {
    toFun := fun x => field (f x)
    map_add' := by
      intro x y
      apply bool_inj
      rw [bool_add,to_bool,to_bool,to_bool,h]
    map_smul' := by
      intro r x
      rcases casesF r with rfl|rfl <;> simp [hz,field] }
  exact ⟨l,fun x => to_bool _⟩

theorem basis (hf : Full c a) : ∃ L : Lin5, ∀ x, std c x = a.t (L x) := by
  have hh (x : X) : has c (a.t x) = true := (hf _).mp ⟨x,rfl⟩
  obtain ⟨f,hf'⟩ := dual_of (f := u0 c ∘ a.t) (by
    intro x y
    simp only [Function.comp_apply,a.ht.plus]
    exact (plus_coords _ _ _ (hh x) (hh y)).1)
  obtain ⟨g,hg⟩ := dual_of (f := u1 c ∘ a.t) (by
    intro x y
    simp only [Function.comp_apply,a.ht.plus]
    exact (plus_coords _ _ _ (hh x) (hh y)).2)
  simp only [Function.comp_apply] at hf' hg
  have he (x : X) : tag c (bool (f x)) (bool (g x)) = a.t x := by
    rw [hf',hg]
    exact beq_iff_eq.mp (hh x)
  obtain ⟨v,hv⟩ := (hf _).mpr (basic c true false).2.2
  obtain ⟨L,_,hL⟩ := choose_basis 0 f v (by simp) (by
    apply bool_inj
    rw [hf',hv,(basic _ _ _).1]
    simp [bool])
  by_cases h : two c = true
  · obtain ⟨w,hw⟩ := (hf _).mpr (basic c false true).2.2
    have hz (i : D) (hi : i.val < (1 : D).val) : L.symm w i = 0 := by
      have hi' : i = 0 := Fin.ext (by change i.val < 1 at hi; omega)
      rw [hi',← hL (L.symm w),L.apply_symm_apply]
      apply bool_inj
      rw [hf',hw,(basic _ _ _).1]
      simp [bool]
    have hone : pre g L (L.symm w) = 1 := by
      change g (L (L.symm w)) = 1
      rw [L.apply_symm_apply]
      apply bool_inj
      rw [hg,hw,(basic _ _ _).2.1,h]
      simp [bool]
    obtain ⟨M,hM,hm⟩ := choose_basis 1 (pre g L) _ hz hone
    refine ⟨M.trans L,fun x => ?_⟩
    rw [LinearEquiv.trans_apply,← he,hL,hM 0 (by decide),show g (L (M x)) = x 1 from hm x]
    rfl
  · have hq : q c = 0 := by
      have aux : ∀ j, two j ≠ true → q j = 0 := by decide +kernel
      exact aux c h
    refine ⟨L,fun x => ?_⟩
    rw [← he,hL]
    simp [std,tag,hq]

theorem standard (a : Data 5) : ∃ (c : Row) (q : Form), Nonempty ((data c q).M ≃* a.M) := by
  obtain ⟨c,b,hi,hf,⟨g⟩⟩ := normal_row a
  obtain ⟨L,hL⟩ := basis hf
  obtain ⟨q,hq⟩ := pull_Q b.q L
  have hl : b.Linear (data c q) := ⟨hi.symm,L,hL,hq⟩
  obtain ⟨f⟩ := Data.linear_iso hl
  exact ⟨c,q,⟨f.trans g⟩⟩

def rank (c : Row) : ℕ := if two c then 2 else 1

theorem keep (c : Row) (L : Lin5) : (∀ x, std c x = std c (L x)) ↔ Fix (rank c) L := by
  constructor
  · intro h i hi x
    have hh := h x
    unfold std at hh
    by_cases hz : i = 0
    · subst i
      exact bool_inj (by simpa only [(basic c _ _).1] using (congrArg (u0 c) hh).symm)
    have ht : two c = true := by unfold rank at hi; split at hi <;> simp_all <;> omega
    rw [rank,ht] at hi
    have he : i = 1 := (by decide : ∀ k : D, k ≠ 0 → k.val < 2 → k = 1) i hz hi
    rw [he]
    exact bool_inj (by simpa only [(basic c _ _).2.1,ht,Bool.true_and] using (congrArg (u1 c) hh).symm)
  intro h x
  have h0 := h 0 (by unfold rank; split <;> decide) x
  rw [std,std,h0]
  by_cases ht : two c = true
  · rw [h 1 (by simp [rank,ht])]
  have aux : ∀ j, two j ≠ true → q j = 0 := by decide +kernel
  simp [tag,aux c ht]

end Row
end Gruppen2048.Flat.S
