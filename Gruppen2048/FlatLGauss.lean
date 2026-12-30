module
public import Gruppen2048.FlatLNewLift

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192


open Binary
abbrev X := Vec 4
abbrev D := Fin 4
abbrev Lin4 := X ≃ₗ[F] X
abbrev Dual := X →ₗ[F] F

def co (i : D) : Dual := LinearMap.proj i

def transv (i j : D) (h : i ≠ j) : Lin4 :=
  let f : X → X := fun x => x + x j • unit i
  have hh : Function.Involutive f := by
    intro x
    simp [f,unit,h,add_assoc,← add_smul,twice]
  { toFun := f
    invFun := f
    left_inv := hh
    right_inv := hh
    map_add' := by
      intro x y
      simp only [f,Pi.add_apply,add_smul]
      abel
    map_smul' := by
      intro r x
      simp [f,smul_add,mul_smul] }

def Fix (r : ℕ) (g : Lin4) : Prop := ∀ i : D, i.val < r → ∀ x, g x i = x i

theorem transv_apply {i j : D} (h : i ≠ j) (x : X) (k : D) :
    transv i j h x k = x k + if i = k then x j else 0 := by
  change (x + x j • unit i) k = _
  simp [unit]

theorem transv_twice {i j : D} (h : i ≠ j) (x : X) :
    transv i j h (transv i j h x) = x := (transv i j h).symm_apply_apply _

theorem transv_fix {i j : D} (h : i ≠ j) {r : ℕ} (hi : r ≤ i.val) : Fix r (transv i j h) := by
  intro k hk x
  rw [transv_apply,ite_eq_right (show i ≠ k from fun e => (Nat.not_lt_of_ge hi) (e.symm ▸ hk)),add_zero]

theorem Fix.trans {r : ℕ} {f g : Lin4} (hf : Fix r f) (hg : Fix r g) : Fix r (f.trans g) := by
  intro i hi x
  rw [LinearEquiv.trans_apply,hg _ hi,hf _ hi]

def pre (f : Dual) (g : Lin4) := f.comp g.toLinearMap

theorem eval_pre (f : Dual) {i j : D} (h : i ≠ j) (k : D) :
    pre f (transv i j h) (unit k) = f (unit k) + if k = j then f (unit i) else 0 := by
  change f (unit k + unit k j • unit i) = _
  rw [map_add,map_smul]
  by_cases hk : k = j <;> simp [unit,hk]

theorem basis_exp (x : X) : (∑ i, x i • unit i) = x := by
  funext j
  rw [Finset.sum_apply,Fintype.sum_eq_single j]
  · simp [unit]
  · intro i hij
    simp [unit,hij]

theorem clear (k : D) (P : Dual → Prop) (start : P (co k))
    (step : ∀ (f : Dual) (i j : D) (h : i ≠ j), k.val ≤ i.val →
      P (pre f (transv i j h)) → P f)
    (f : Dual) (hk : f (unit k) = 1) : P f := by
  suffices ∀ s : Finset D, ∀ g : Dual, g (unit k) = 1 →
      (∀ j, j ≠ k → j ∉ s → g (unit j) = 0) → P g from
    this Finset.univ f hk (fun j _ hj => (hj (Finset.mem_univ _)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg h
    have he : g = co k := by
      apply LinearMap.ext
      intro x
      have hh (i : D) : g (unit i) = co k (unit i) := by
        change g (unit i) = unit i k
        by_cases hi : i = k
        · rw [hi,hg]; simp [unit]
        rw [h i hi (by simp)]
        simp [unit,hi]
      rw [← basis_exp x,map_sum,map_sum]
      simp only [map_smul,hh]
    rwa [he]
  | @insert j s hj ih =>
    intro g hg h
    by_cases hn : k = j ∨ g (unit j) = 0
    · apply ih g hg
      intro l hl hs
      by_cases he : l = j
      · subst l
        exact hn.resolve_left (Ne.symm hl)
      exact h l hl (by simp [he,hs])
    push Not at hn
    obtain ⟨hne,hn⟩ := hn
    have ho := (casesF (g (unit j))).resolve_left hn
    apply step g k j hne le_rfl
    apply ih
    · rw [eval_pre,hg,ite_eq_right hne,add_zero]
    intro l hl hs
    rw [eval_pre]
    by_cases he : l = j
    · rw [he,ho,hg,ite_eq_left rfl,twice]
    rw [ite_eq_right he,add_zero]
    exact h l hl (by simp [he,hs])

theorem pivot (k : D) (P : Dual → Prop) (start : P (co k))
    (step : ∀ (f : Dual) (i j : D) (h : i ≠ j), k.val ≤ i.val →
      P (pre f (transv i j h)) → P f)
    (f : Dual) (v : X) (hv : ∀ i : D, i.val < k.val → v i = 0) (hf : f v = 1) : P f := by
  rcases casesF (f (unit k)) with h|h
  · have hh : ∃ i : D, k.val ≤ i.val ∧ f (unit i) ≠ 0 := by
      by_contra! hz
      have he : f v = 0 := by
        rw [← basis_exp v,map_sum]
        apply Finset.sum_eq_zero
        intro i _
        rcases lt_or_ge i.val k.val with hi|hi
        · rw [hv _ hi,zero_smul,map_zero]
        rw [map_smul,hz _ hi,smul_zero]
      exact zero_ne_one (he.symm.trans hf)
    obtain ⟨i,hi,hu⟩ := hh
    have hn : i ≠ k := fun he => hu (he.symm ▸ h)
    apply step f i k hn hi
    apply clear k P start step
    rw [eval_pre,h,ite_eq_left rfl,zero_add]
    exact (casesF _).resolve_left hu
  exact clear k P start step f h

theorem choose_basis (k : D) (f : Dual) (v : X)
    (hv : ∀ i : D, i.val < k.val → v i = 0) (hf : f v = 1) :
    ∃ L : Lin4, Fix k.val L ∧ ∀ x, f (L x) = x k := by
  apply pivot k (fun f => ∃ L : Lin4, Fix k.val L ∧ ∀ x, f (L x) = x k) _ _ f v hv hf
  · exact ⟨LinearEquiv.refl _ _,fun _ _ _ => rfl,fun _ => rfl⟩
  rintro g i j h hi ⟨L,hL,hg⟩
  exact ⟨L.trans (transv i j h),hL.trans (transv_fix h hi),hg⟩

theorem gauss (r : ℕ) (P : Lin4 → Prop) (id : P (LinearEquiv.refl _ _))
    (step : ∀ (L : Lin4) (i j : D) (h : i ≠ j), r ≤ i.val →
      P ((transv i j h).trans L) → P L)
    (L : Lin4) (h : Fix r L) : P L := by
  suffices ∀ n : ℕ, r ≤ n → ∀ M : Lin4, Fix n M → P M from this r le_rfl L h
  intro n
  by_cases hn : n ≤ 4
  · induction hn using Nat.decreasingInduction with
    | self =>
      intro _ M hm
      have he : M = LinearEquiv.refl F X := by
        apply LinearEquiv.ext; intro x; funext i
        exact hm i i.isLt x
      rwa [he]
    | of_succ n hn ih =>
      intro hr M hm
      let k : D := ⟨n,hn⟩
      let Q (f : Dual) := ∀ N : Lin4, Fix n N → pre (co k) N = f → P N
      have hq : Q (co k) := by
        intro N hN hco
        apply ih (by omega) N
        intro i hi x
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|hi
        · exact hN _ hi x
        have he : i = k := Fin.ext hi
        rw [he]
        exact DFunLike.congr_fun hco x
      have hs : ∀ (f : Dual) (i j : D) (h : i ≠ j), k.val ≤ i.val →
          Q (pre f (transv i j h)) → Q f := by
        intro f i j h hi hp N hN hco
        apply step N i j h (hr.trans hi)
        apply hp _ ((transv_fix h hi).trans hN)
        rw [← hco]
        rfl
      have hv (i : D) (hi : i.val < k.val) : M.symm (unit k) i = 0 := by
        rw [← hm i hi (M.symm (unit k)),M.apply_symm_apply]
        simp [unit,show k ≠ i from fun e => (Nat.lt_irrefl _) (e ▸ hi : i.val < i.val)]
      have hf : pre (co k) M (M.symm (unit k)) = 1 := by
        change M (M.symm (unit k)) k = 1
        rw [M.apply_symm_apply]
        simp [unit]
      exact pivot k Q hq hs _ _ hv hf M hm rfl
  intro _ M hm
  have he : M = LinearEquiv.refl F X := by
    apply LinearEquiv.ext; intro x; funext i
    exact hm i (by omega) x
  rwa [he]


open Binary
abbrev Form := Factor.Coeff 4

def valQ (q : Form) (x : X) := bool (Factor.level q x x)

theorem pull_Q (q : Form) (L : Lin4) : ∃ r : Form, ∀ x, valQ r x = valQ q (L x) := by
  let f (x : X) := diag q (L x)
  have he : diag (columns f) = f := by
    apply reconstruct
    · simp [f,diag,bil]
    intro x y z
    simpa only [pol,f,map_add] using pol_diag_add q (L x) (L y) (L z)
  refine ⟨columns f,fun x => ?_⟩
  change bool (Third.toField (diag (columns f) x)) = bool (Third.toField (f x))
  rw [he]


end Gruppen2048.Flat.L
