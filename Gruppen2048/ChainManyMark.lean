module

public import Gruppen2048.ChainManySol

/-! # Marken in Koordinaten für beliebiges k -/

@[expose] public section

namespace Gruppen2048.Chain.Many

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold Gruppen2048.Chain.Cell

variable {d k l : ℕ} (P : First d) (A : First k) (C b : Covec d) (u : Fin k → Covec d) (t : Covec d) (q : Forms d k)

def mark : Mark d k where
  C := C
  b := b
  tau := t
  mu := (muX u).flip
  q := fun v j => toField (diag (q j) v)

theorem muX_apply (x : Vec k) (v : Vec d) : muX u x v = ∑ j, x j * u j v := by
  rw [muX,LinearMap.sum_apply,LinearMap.sum_apply]; rfl

theorem mark_mu (v : Vec d) (w : Vec k) : (mark C b u t q).mu v w = ∑ j, w j * u j v := muX_apply u w v

theorem muX_unit (j : Fin k) : muX u (unit j) = u j := by
  refine LinearMap.ext fun v => ?_
  rw [muX_apply,Fintype.sum_eq_single j]
  · change (if j = j then (1:F) else 0) * _ = _
    rw [ite_eq_left rfl,one_mul]
  · intro i hi
    change (if j = i then (1:F) else 0) * _ = 0
    rw [ite_eq_right (Ne.symm hi),zero_mul]

theorem vec_sum (w : Vec k) : w = ∑ j, w j • unit j := by
  funext i
  rw [Finset.sum_apply,Fintype.sum_eq_single i]
  · change _ = w i * (if i = i then (1:F) else 0)
    rw [ite_eq_left rfl,mul_one]
  · intro j hj
    change w j * (if j = i then (1:F) else 0) = 0
    rw [ite_eq_right hj,mul_zero]

theorem diag_comb (y : Vec k) (v : Vec d) : toField (diag (comb y q) v) = ∑ j, y j * toField (diag (q j) v) := by
  let f : Coeffs d →ₗ[F] F := { toFun := fun c => toField (diag c v)
                                map_add' := fun a b => by rw [Third.diag_add,map_add]
                                map_smul' := fun s c => by
                                  rcases dich s with h | h <;> rw [h]
                                  · rw [zero_smul,Third.diag_zero,map_zero]; exact (zero_mul _).symm
                                  · rw [one_smul]; exact (one_mul _).symm }
  change f (comb y q) = ∑ j, y j * f (q j)
  rw [comb_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul f _ _

theorem mark_Q (v : Vec d) : (mark C b u t q).Q v = toField (diag (lineForm C b) v) := single_Q C b 0 0 0 v

theorem mark_quad : ∃ a : Pair d → Vec k, diag a = (mark C b u t q).q := by
  refine ⟨fun p j => toField (q j p),funext fun v => funext fun j => ?_⟩
  change (∑ p : Pair d, (_ : Vec k)) j = toField (∑ p : Pair d, (_ : Vec 1))
  rw [Finset.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun p _ => (map_smul toField _ _).symm

theorem lawQ_eq : lawQ u q = lawMap d (∑ j, fill (u j,0) (q j)) := by
  rw [lawQ,LinearMap.sum_apply,map_sum]; rfl

theorem expand_add (a b : ArrayQ d) (v : Vec d) : expand (a+b) v = expand a v + expand b v := by
  simp only [expand,Pi.add_apply,smul_add,Finset.sum_add_distrib]

theorem expand_sum (a : Fin k → ArrayQ d) (v : Vec d) : expand (∑ j, a j) v = ∑ j, expand (a j) v := by
  let f : ArrayQ d →+ Target d := AddMonoidHom.mk' (fun a => expand a v) (fun a b => expand_add a b v)
  exact map_sum f a Finset.univ

theorem mark_law (o : Coeffs d) : (mark C b u t q).Law o ↔
    lawQ u q + lawMap d (fillTau C b t) + lawMap d (fill (C,1) o) = 0 := by
  rw [lawQ_eq,← map_add,← map_add,law_expand]
  let W : Vec d → Covec d := fun v => muX u ((mark C b u t q).q v)
  have he : expand (∑ j, fill (u j,0) (q j) + fillTau C b t + fill (C,1) o) = fun v =>
      (W v + (mark C b u t q).Q v • t + toField (diag o v) • C,toField (diag o v)) := by
    funext v
    rw [expand_add,expand_add,expand_sum,mark_Q]
    have e1 : ∑ j, expand (fill (u j,(0:F)) (q j)) v = (W v,0) := by
      refine Prod.ext (LinearMap.ext fun z => ?_) ?_
      · rw [Prod.fst_sum,LinearMap.sum_apply,muX_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [fill_expand]; rfl
      · rw [Prod.snd_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [fill_expand]; exact mul_zero _
    have e2 : expand (fillTau C b t) v = (toField (diag (lineForm C b) v) • t,0) := by
      change expand (fill (t,0) (lineForm C b)) v = _
      rw [fill_expand]; exact Prod.ext rfl (mul_zero _)
    rw [e1,e2,fill_expand]
    refine Prod.ext rfl ?_
    change (0:F) + 0 + toField (diag o v) * 1 = _
    rw [zero_add,zero_add,mul_one]
  rw [he]
  have hQ : ∀ x v, (mark C b u t q).Q (v+x) = (mark C b u t q).Q v + (mark C b u t q).Q x + (mark C b u t q).Qpol x v := by
    intro x v; simp only [Mark.Q,Mark.Qpol,map_add]; ring
  have hW : ∀ x v, (mark C b u t q).mu v (pol (mark C b u t q).q x v) = W (v+x) v - W x v - W v v := by
    intro x v
    rw [pol,map_sub,map_sub,add_comm x v]; rfl
  have key : ∀ x v, C x * toField (diag o v) + (1 + C v) * toField (pol (diag o) x v) + t x * (mark C b u t q).Q v
      + t v * (mark C b u t q).Qpol x v + (mark C b u t q).mu x ((mark C b u t q).q v) + (mark C b u t q).mu v (pol (mark C b u t q).q x v) =
      (tensorPol (fun v => ((W v + (mark C b u t q).Q v • t + toField (diag o v) • C,toField (diag o v)) : Target d)) v x).2
      + ((tensorPol (fun v => ((W v + (mark C b u t q).Q v • t + toField (diag o v) • C,toField (diag o v)) : Target d)) v x).1 v
      + (W v + (mark C b u t q).Q v • t + toField (diag o v) • C) x) := by
    intro x v
    change _ = (toField (diag o (v+x)) - toField (diag o v) - toField (diag o x)) +
      (((W (v+x) v + (mark C b u t q).Q (v+x) * t v + toField (diag o (v+x)) * C v)
        - (W v v + (mark C b u t q).Q v * t v + toField (diag o v) * C v)
        - (W x v + (mark C b u t q).Q x * t v + toField (diag o x) * C v))
      + (W v x + (mark C b u t q).Q v * t x + toField (diag o v) * C x))
    rw [hW,hQ]
    change _ + W v x + _ = _
    simp only [pol,map_sub,add_comm v x]
    ring
  constructor
  · intro h v x
    exact (key x v).symm.trans (h x v)
  · intro h x v
    exact (key x v).trans (h v x)

theorem exists_mark (M : Mark d k) (h : ∃ a : Pair d → Vec k, diag a = M.q) : ∃ C b u t q, M = mark C b u t q := by
  obtain ⟨a,ha⟩ := h
  refine ⟨M.C,M.b,fun j => M.mu.flip (unit j),M.tau,fun j p => fromField (a p j),
    Mark.ext rfl rfl rfl (LinearMap.ext fun v => LinearMap.ext fun w => ?_) (funext fun v => funext fun j => ?_)⟩
  · rw [mark_mu]
    conv_lhs => rw [vec_sum w,map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul (M.mu v) _ _
  · rw [← ha]
    change (∑ p : Pair d, (_ : Vec k)) j = toField (∑ p : Pair d, (_ : Vec 1))
    rw [Finset.sum_apply,map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul,toField_from]; rfl

theorem dual_vec (U : Vec k →ₗ[F] F) (w : Vec k) : U w = ∑ j, U (unit j) * w j := by
  conv_lhs => rw [vec_sum w,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem mark_good : (mark C b u t q).Good ↔ lineForm C b ≠ 0 ∧
    (∃ o, lawQ u q + lawMap d (fillTau C b t) + lawMap d (fill (C,1) o) = 0) ∧
      ∀ y, comb y q ∈ Submodule.span F {lineForm C b} → y = 0 := by
  constructor
  · rintro ⟨_,⟨o,ho⟩,hf⟩
    refine ⟨fun h => ?_,⟨o,(mark_law C b u t q o).mp ho⟩,fun y hy => ?_⟩
    · have := hf 1 0 (fun v => by rw [mark_Q,h,Third.diag_zero,map_zero]; simp)
      exact one_ne_zero this.1
    · obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hy
      let U : Vec k →ₗ[F] F := ∑ j, y j • LinearMap.proj j
      have hU : ∀ w, U w = ∑ j, y j * w j := fun w => by rw [LinearMap.sum_apply]; rfl
      have h0 := (hf a U fun v => by
        have h1 := diag_comb q y v
        have h2 : toField (diag (a • lineForm C b) v) = a * toField (diag (lineForm C b) v) := by
          rcases dich a with h | h <;> rw [h]
          · rw [zero_smul,Third.diag_zero,map_zero,zero_mul]
          · rw [one_smul,one_mul]
        rw [mark_Q,hU,← h2,ha,h1]
        exact CharTwo.add_self_eq_zero _).2
      funext j
      have h3 := LinearMap.congr_fun h0 (unit j)
      rw [hU,Fintype.sum_eq_single j] at h3
      · change y j * (if j = j then (1:F) else 0) = 0 at h3
        rwa [ite_eq_left rfl,mul_one] at h3
      · intro i hi
        change y i * (if j = i then (1:F) else 0) = 0
        rw [ite_eq_right (Ne.symm hi),mul_zero]
  · rintro ⟨h0,⟨o,ho⟩,h2⟩
    refine ⟨mark_quad C b u t q,⟨o,(mark_law C b u t q o).mpr ho⟩,fun a U h => ?_⟩
    let y : Vec k := fun j => U (unit j)
    have h3 : comb y q = a • lineForm C b := by
      refine Third.diag_injective (funext fun v => toField_inj ?_)
      have h4 := h v
      rw [mark_Q,dual_vec U] at h4
      have h5 : toField (diag (a • lineForm C b) v) = a * toField (diag (lineForm C b) v) := by
        rcases dich a with h | h <;> rw [h]
        · rw [zero_smul,Third.diag_zero,map_zero,zero_mul]
        · rw [one_smul,one_mul]
      rw [diag_comb,h5]
      exact (CharTwo.add_eq_zero.mp h4).symm
    have h4 := h2 y (h3 ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    have h5 : U = 0 := LinearMap.ext fun w => by
      rw [dual_vec U]
      exact Finset.sum_eq_zero fun j _ => by rw [show U (unit j) = 0 from congrFun h4 j,zero_mul]
    refine ⟨?_,h5⟩
    rw [h4,comb_apply] at h3
    simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero] at h3
    exact (smul_eq_zero.mp h3.symm).resolve_right h0

/-- μ ist fest unter (P,A). -/
def MuFixed : Prop := ∀ j, pullForm P (u j) = muX u (A (unit j))

theorem muFixed_iff : MuFixed P A u ↔ ∀ v w, muX u (A.symm w) (P.symm v) = muX u w v := by
  have e : ∀ w, moveForm P (muX u w) = ∑ j, w j • pullForm P (u j) := by
    intro w
    conv_lhs => rw [vec_sum w,map_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul,muX_unit]; rfl
  constructor
  · intro h v w
    have h1 : moveForm P (muX u (A.symm w)) = muX u w := by
      rw [e]
      conv_rhs => rw [← A.apply_symm_apply w,vec_sum (A.symm w),map_sum,map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [h j,map_smul,map_smul]
    exact LinearMap.congr_fun h1 v
  · intro h j
    refine LinearMap.ext fun v => ?_
    have := h v (A (unit j))
    rw [A.symm_apply_apply,muX_unit] at this
    exact this

theorem mark_fixed (x : Vec k) (s : F) :
    (P,(⟨A,x,s⟩ : Turn k)) • mark C b u t q = mark C b u t q ↔
      pullForm P C = C ∧ pullForm P b = b + s • C ∧ MuFixed P A u ∧
      t + moveForm P t + muX u x = 0 ∧ q + turnQ P A q + spreadX C b x = 0 := by
  let g : First d × Turn k := (P,⟨A,x,s⟩)
  let M := mark C b u t q
  have e1 : ∀ v, (g • M).C v = C (P.symm v) := fun v => rfl
  have e2 : ∀ v, (g • M).b v = b (P.symm v) + s * C (P.symm v) := fun v => rfl
  have e3 : ∀ v, (g • M).tau v = t (P.symm v) + muX u (A.symm x) (P.symm v) := fun v => rfl
  have e4 : ∀ v w, (g • M).mu v w = muX u (A.symm w) (P.symm v) := fun v w => rfl
  have e5 : ∀ v i, (g • M).q v i = toField (diag (turnQ P A q i) v) + x i * M.Q (P.symm v) := by
    intro v i
    have h1 : turnQ P A q i = changeCoeffs P 1 (comb (fun j => A (unit j) i) q) := rfl
    rw [h1,Mark.diag_change,diag_comb]
    change (A (M.q (P.symm v)) + M.Q (P.symm v) • x) i = _
    rw [Pi.add_apply]
    refine congrArg₂ _ ?_ (mul_comm _ _)
    conv_lhs => rw [vec_sum (M.q (P.symm v)),map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; exact mul_comm _ _
  have hx : ∀ v i, toField (diag (spreadX C b x i) v) = x i * M.Q v := by
    intro v i
    rw [mark_Q]
    change toField (diag (x i • lineForm C b) v) = _
    rcases dich (x i) with h | h <;> rw [h]
    · rw [zero_smul,Third.diag_zero,map_zero,zero_mul]
    · rw [one_smul,one_mul]
  have hq : q + turnQ P A q + spreadX C b x = 0 ↔ ∀ v i, toField (diag (q i) v) + toField (diag (turnQ P A q i) v) + x i * M.Q v = 0 := by
    constructor
    · intro h v i
      have : toField (diag ((q + turnQ P A q + spreadX C b x) i) v) = 0 := by
        rw [h]; exact (congrArg toField (Third.diag_zero v)).trans (map_zero _)
      rw [← hx,← map_add,← map_add,← Third.diag_add,← Third.diag_add]; exact this
    · intro h
      funext i
      refine Third.diag_injective (funext fun v => toField_inj ?_)
      have := h v i
      rw [← hx,← map_add,← map_add,← Third.diag_add,← Third.diag_add] at this
      exact this.trans ((congrArg toField (Third.diag_zero v)).trans (map_zero _)).symm
  rw [hq]
  constructor
  · intro h
    change g • M = M at h
    have hC : pullForm P C = C := LinearMap.ext fun v => by
      change C (P.symm v) = C v
      rw [← e1,h]; rfl
    have hu : MuFixed P A u := (muFixed_iff P A u).mpr fun v w => by rw [← e4,h]; rfl
    refine ⟨hC,LinearMap.ext fun v => ?_,hu,LinearMap.ext fun v => ?_,fun v i => ?_⟩
    · have h1 := e2 v
      have h2 : C (P.symm v) = C v := LinearMap.congr_fun hC v
      rw [h,h2] at h1
      change b (P.symm v) = b v + s * C v
      change b v = _ at h1
      linear_combination -h1 - s * C v * two_eq
    · have h1 := e3 v
      rw [h,(muFixed_iff P A u).mp hu] at h1
      change t v = _ at h1
      change t v + t (P.symm v) + muX u x v = 0
      linear_combination h1 + (t (P.symm v) + muX u x v) * two_eq
    · have h1 := e5 v i
      have h2 : M.Q (P.symm v) = M.Q v := by rw [← Mark.smul_Q M g v,h]
      rw [h,h2] at h1
      change toField (diag (q i) v) = _ at h1
      linear_combination h1 + (toField (diag (turnQ P A q i) v) + x i * M.Q v) * two_eq
  · rintro ⟨hC,hb,hu,ht,hq⟩
    have hC' : ∀ v, C (P.symm v) = C v := LinearMap.congr_fun hC
    have hb' : ∀ v, b (P.symm v) = b v + s * C v := LinearMap.congr_fun hb
    change g • M = M
    refine Mark.ext (LinearMap.ext fun v => (e1 v).trans (hC' v)) (LinearMap.ext fun v => ?_) (LinearMap.ext fun v => ?_)
      (LinearMap.ext fun v => LinearMap.ext fun w => ?_) (funext fun v => funext fun i => ?_)
    · rw [e2,hC',hb']
      change _ = b v
      linear_combination (s * C v) * two_eq
    · rw [e3,(muFixed_iff P A u).mp hu]
      have := LinearMap.congr_fun ht v
      change t v + t (P.symm v) + muX u x v = 0 at this
      change _ = t v
      linear_combination this - t v * two_eq
    · rw [e4,(muFixed_iff P A u).mp hu]; rfl
    · have hQ : M.Q (P.symm v) = M.Q v := by
        change (b (P.symm v) + C (P.symm v)) * b (P.symm v) = (b v + C v) * b v
        rw [hC',hb']
        generalize b v = p; generalize C v = r
        clear * -
        revert p r s; decide
      rw [e5,hQ]
      change _ = toField (diag (q i) v)
      linear_combination hq v i - toField (diag (q i) v) * two_eq

/-- Der Anteil der Verschiebungen ohne q. -/
def ground : Submodule F (Coeffs d) :=
  LinearMap.range (changeCoeffs P 1 - LinearMap.id) ⊔ (LinearMap.range (lineLinear C) ⊔ ⨆ j, LinearMap.range (prodLin (u j)))

theorem line_ground : lineForm C b ∈ ground P C u :=
  Submodule.mem_sup_right (Submodule.mem_sup_left ⟨b,rfl⟩)

theorem mark_slack : (mark C b u t q).slack ⊔ LinearMap.range (changeCoeffs P 1 - LinearMap.id) =
    ground P C u ⊔ LinearMap.range (combAt q) := by
  have h1 : (mark C b u t q).slack = (LinearMap.range (lineLinear C) ⊔ ⨆ j, LinearMap.range (prodLin (u j))) ⊔ LinearMap.range (combAt q) := by
    apply le_antisymm
    · rintro c ⟨U,n,h⟩
      let y : Vec k := fun j => U (unit j)
      let e' := c + comb y q + lineForm C n
      have hy : ∀ v, toField (diag (comb y q) v) = U ((mark C b u t q).q v) := by
        intro v; rw [diag_comb,dual_vec U]; rfl
      have hd : ∀ v, toField (diag e' v) = toField (diag c v) + U ((mark C b u t q).q v) + (n v + C v * n v) := by
        intro v
        rw [Third.diag_add,Third.diag_add,lineForm_diag,map_add,map_add,toField_from,hy]
      let D : Datum (Vec d) (Vec k) := {
        sign := 0
        root := 0
        tau := 0
        mid := 0
        act := AddMonoidHom.mk' (fun v => ((mark C b u t q).mu v).toAddMonoidHom) (fun v w => AddMonoidHom.ext fun z => by
          change (mark C b u t q).mu (v+w) z = (mark C b u t q).mu v z + (mark C b u t q).mu w z
          rw [map_add]; rfl)
        form := 0
        top := 0 }
      obtain ⟨S,hS⟩ := D.vanish_act (scalarHom e') (fun v hv => by
        rw [scalar_diag,hd,h v (LinearMap.ext fun w => hv w)]
        change U _ + n v + C v * n v + U _ + _ = 0
        linear_combination (U ((mark C b u t q).q v) + n v + C v * n v) * two_eq)
      let T : Fin k → Covec d := fun j => (LinearMap.proj j).comp (S.toZModLinearMap 2)
      have hl : ∑ j, prodLin (u j) (T j) = e' := by
        refine Third.diag_injective (funext fun v => toField_inj ?_)
        let f : Coeffs d →+ F := AddMonoidHom.mk' (fun c => toField (diag c v)) (fun a b => by rw [Third.diag_add,map_add])
        have h2 : f (∑ j, prodLin (u j) (T j)) = ∑ j, S v j * u j v := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          change toField (diag (productCol (u j) (T j)) v) = _
          rw [diag_productCol,toField_from,mul_comm]; rfl
        change f _ = toField (diag e' v)
        have h3 : (scalarHom e') v v = toField (diag e' v) := scalar_diag e' v
        rw [h2,← h3,hS v]
        exact (mark_mu C b u t q v (S v)).symm
      have hc : c = lineForm C n + ∑ j, prodLin (u j) (T j) + comb y q := by
        rw [hl]
        have h5 : lineForm C n + (c + comb y q + lineForm C n) + comb y q =
          c + (lineForm C n + lineForm C n) + (comb y q + comb y q) := by abel
        rw [h5,coeff_twice,coeff_twice,add_zero,add_zero]
      rw [hc]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨n,rfl⟩ (Submodule.sum_mem _ fun j _ =>
        Submodule.mem_iSup_of_mem j ⟨T j,rfl⟩)) ⟨y,rfl⟩
    · refine sup_le (sup_le ?_ (iSup_le fun j => ?_)) ?_
      · rintro _ ⟨n,rfl⟩
        refine ⟨0,n,fun v _ => ?_⟩
        rw [lineLinear_apply,lineForm_diag,toField_from,LinearMap.zero_apply,zero_add]; rfl
      · rintro _ ⟨m,rfl⟩
        refine ⟨0,0,fun v hv => ?_⟩
        have h2 : u j v = 0 := by
          have h3 := LinearMap.congr_fun (show (mark C b u t q).mu v = 0 from hv) (unit j)
          change muX u (unit j) v = 0 at h3
          rwa [muX_unit] at h3
        change toField (diag (productCol (u j) m) v) = _
        rw [diag_productCol,toField_from,h2]; simp
      · rintro _ ⟨y,rfl⟩
        refine ⟨∑ j, y j • LinearMap.proj j,0,fun v _ => ?_⟩
        change toField (diag (comb y q) v) = _
        rw [diag_comb,LinearMap.zero_apply,mul_zero,add_zero,add_zero,LinearMap.sum_apply]; rfl
  rw [h1,ground,sup_comm _ (LinearMap.range (changeCoeffs P 1 - LinearMap.id)),sup_assoc,sup_assoc,sup_assoc]

end Gruppen2048.Chain.Many
