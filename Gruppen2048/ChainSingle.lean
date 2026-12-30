module

public import Gruppen2048.ChainSol

/-! # Marken mit einem weiteren Erzeuger der zweiten Schicht -/

@[expose] public section

namespace Gruppen2048.Chain.Cell

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold

variable {d m : ℕ}

def prodLin (u : Covec d) : Covec d →ₗ[F] Coeffs d where
  toFun l := productCol u l
  map_add' := productCol_add_right u
  map_smul' c l := productCol_smul_right c u l

variable (P : First d) (C b u : Covec d)

/-- Die Verschiebungen ohne q zusammen mit dem Bild von P - 1. -/
def base : Submodule F (Coeffs d) :=
  LinearMap.range (changeCoeffs P 1 - LinearMap.id) ⊔ (LinearMap.range (lineLinear C) ⊔ LinearMap.range (prodLin u))

theorem line_mem : lineForm C b ∈ base P C u :=
  Submodule.mem_sup_right (Submodule.mem_sup_left ⟨b,rfl⟩)

theorem base_span {ps : Places} {fs : List ℕ} (hp : GoodPlaces d m ps)
    (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs) :
    base P C u = Submodule.span F (vectors (coeffCodec hp) (slackWords d m ps fs (covecCode C) (covecCode b) (covecCode u))) := by
  have h1 : Submodule.span F (vectors (coeffCodec hp) ((List.range d).map fun i => productWord ps (covecCode u) (2^i))) =
      LinearMap.range (prodLin u) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro v ⟨x,hx,hv⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      refine ⟨coordForm ⟨i,List.mem_range.mp hi⟩,(coeffCodec hp).injective ?_⟩
      rw [hv]
      have := productWord_eq hp u (coordForm ⟨i,List.mem_range.mp hi⟩)
      rw [covec_coord] at this; exact this.symm
    · rintro _ ⟨l,rfl⟩
      rw [covec_eq_sum l,map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩,?_⟩)
      have := productWord_eq hp u (coordForm i)
      rw [covec_coord] at this; exact this.symm
  have h0 : vectors (coeffCodec hp) (slackWords d m ps fs (covecCode C) (covecCode b) (covecCode u)) =
      vectors (coeffCodec hp) ([lineWord ps (covecCode C) (covecCode b)] ++ (deltaWords m fs ++ (supportWords d ps (covecCode C) ++
        (List.range d).map fun i => productWord ps (covecCode u) (2^i)))) := rfl
  rw [h0,vectors_append,vectors_append,vectors_append,Submodule.span_union,Submodule.span_union,Submodule.span_union,h1,
    deltaWords_span hf,supportWords_span,lineLinear_range,lineWord_singleton]
  symm
  refine sup_eq_right.mpr (Submodule.span_le.mpr ?_)
  rintro _ rfl
  exact line_mem P C b u

theorem slack_bound {ps : Places} {fs : List ℕ} (hp : GoodPlaces d m ps)
    (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs) (C b u : ℕ) :
    ∀ w ∈ slackWords d m ps fs C b u, w < 2^m := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact lineWord_bound hp _ _
  rcases List.mem_append.mp hw with hw | hw
  · exact deltaWords_bound hf w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact supportWords_bound hp _ w hw
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact productWord_bound hp _ _

theorem sol_dim {ps : Places} {ts : List Test} {gs fs : List ℕ} (hp : GoodPlaces d m ps) (ht : Covers d ts)
    (hg : DualColumns P gs) (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs) (E : Submodule F (Coeffs d)) (ws : List ℕ)
    (hb : ∀ w ∈ ws, w < 2^m) (hE : E = Submodule.span F (vectors (coeffCodec hp) ws)) :
    Nat.card (sol P C b u E) = 2^(Module.finrank F E + (m + 1 + if covecCode C = 0 then 0 else 1) -
      boundedRank (ts.length + (m+d)) (ws.map (qWord ts.length (table d m ps ts (covecCode u)) fs) ++
        restWords d m ps ts gs (covecCode C) (covecCode b) (covecCode u))) := by
  classical
  have h1 := sol_rank P C b u E
  rw [← system_rank P C b u hp ht hg hf E ws hb hE] at h1
  have h2 : Module.finrank F (Coeffs d) = m := (coeffCodec hp).finrank_eq.trans (Module.finrank_fin_fun F)
  have h3 := lineLinear_rank C
  rw [lineLinear_range] at h3
  have h4 : covecCode C = 0 ↔ C = 0 := validPair_code_zero C
  rw [Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod]
  congr 1
  rw [h2,h3] at h1
  by_cases hC : C = 0
  · rw [ite_eq_left hC] at h1
    rw [ite_eq_left (h4.mpr hC)]; omega
  · rw [ite_eq_right hC] at h1
    rw [ite_eq_right (fun h => hC (h4.mp h))]
    have : 0 < d := by
      by_contra h
      obtain rfl : d = 0 := by omega
      exact hC (LinearMap.ext fun v => by rw [Subsingleton.elim v 0,map_zero,map_zero])
    omega

theorem units_span {ps : Places} (hp : GoodPlaces d m ps) :
    (⊤ : Submodule F (Coeffs d)) = Submodule.span F (vectors (coeffCodec hp) ((List.range m).map (2^·))) := by
  refine (eq_top_iff.mpr fun c _ => ?_).symm
  rw [← sum_coord_unit (coeffCodec hp) c]
  refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨2^p.val,List.mem_map.mpr ⟨p.val,List.mem_range.mpr p.isLt,rfl⟩,?_⟩)
  rw [LinearEquiv.apply_symm_apply,deltaWords_unpack_pow]

/-- Der ausgerechnete Wert einer Zelle. -/
theorem cell_value {ps : Places} {ts : List Test} {gs : List ℕ} (hp : GoodPlaces d m ps) (ht : Covers d ts)
    (hg : DualColumns P gs) :
    cell d m ps ts gs (coeffWords ps gs) (covecCode C) (covecCode b) (covecCode u) =
      2^Module.finrank F (Coeffs d ⧸ base P C u) * (Nat.card (sol P C b u ⊤) + Nat.card (sol P C b u (base P C u)) - 4) := by
  have hf := coeffWords_ok hp hg
  have h2 : Module.finrank F (Coeffs d) = m := (coeffCodec hp).finrank_eq.trans (Module.finrank_fin_fun F)
  have hr : boundedRank m (slackWords d m ps (coeffWords ps gs) (covecCode C) (covecCode b) (covecCode u)) =
      Module.finrank F (base P C u) := by
    refine boundedRank_of_span (coeffCodec hp).toLinearMap (coeffCodec hp).injective _ _ ?_
    rw [base_span P C b u hp hf,Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(coeffCodec hp).symm (unpack m x),⟨x,hx,(coeffCodec hp).apply_symm_apply _⟩,(coeffCodec hp).apply_symm_apply _⟩
    · rintro ⟨c,⟨x,hx,hc⟩,rfl⟩
      exact ⟨x,hx,hc.symm⟩
  have hq := (base P C u).finrank_quotient_add_finrank
  rw [sol_dim P C b u hp ht hg hf ⊤ _ (by
      intro w hw
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hw
      exact Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hp')) (units_span hp),
    sol_dim P C b u hp ht hg hf _ _ (slack_bound P hp hf _ _ _) (base_span P C b u hp hf),finrank_top,h2,
    show Module.finrank F (Coeffs d ⧸ base P C u) = m - Module.finrank F (base P C u) by omega]
  unfold cell
  dsimp only
  rw [hr,List.map_map]; rfl

/-! ## Marken -/

/-- Die Marke zu (C,b,τ,μ,q). -/
def single (t : Covec d) (q : Coeffs d) : Mark d 1 where
  C := C
  b := b
  tau := t
  mu := (LinearMap.toSpanSingleton F (Vec 1 →ₗ[F] F) toField).comp u
  q := diag q

theorem single_mu (t : Covec d) (q : Coeffs d) (v : Vec d) (w : Vec 1) :
    (single C b u t q).mu v w = u v * toField w := rfl

theorem single_still (t : Covec d) (q : Coeffs d) (v : Vec d) : v ∈ (single C b u t q).still ↔ u v = 0 := by
  constructor
  · intro h
    have := LinearMap.congr_fun (show (single C b u t q).mu v = 0 from h) (fromField 1)
    rw [single_mu,toField_from,mul_one] at this; exact this
  · intro h
    refine LinearMap.ext fun w => ?_
    rw [single_mu,h,zero_mul]; rfl

theorem single_Q (t : Covec d) (q : Coeffs d) (v : Vec d) :
    (single C b u t q).Q v = toField (diag (lineForm C b) v) := by
  rw [lineForm_diag,toField_from]
  change (b v + C v) * b v = b v + C v * b v
  generalize b v = a; generalize C v = c; revert a c; decide

theorem single_law (t : Covec d) (q o : Coeffs d) : (single C b u t q).Law o ↔
    lawMap d (fill (u,0) q + fill (t,0) (lineForm C b) + fill (C,1) o) = 0 := by
  rw [law_expand]
  have he : expand (fill (u,0) q + fill (t,0) (lineForm C b) + fill (C,1) o) = fun v =>
      (toField (diag q v) • u + (single C b u t q).Q v • t + toField (diag o v) • C,toField (diag o v)) := by
    funext v
    have e1 : ∀ a b : ArrayQ d, expand (a+b) v = expand a v + expand b v := by
      intro a b; simp only [expand,Pi.add_apply,smul_add,Finset.sum_add_distrib]
    rw [e1,e1,fill_expand,fill_expand,fill_expand,single_Q]
    refine Prod.ext rfl ?_
    change toField (diag q v) * 0 + toField (diag (lineForm C b) v) * 0 + toField (diag o v) * 1 = toField (diag o v)
    rw [mul_zero,mul_zero,mul_one,zero_add,zero_add]
  rw [he]
  have hQ : ∀ x v, (single C b u t q).Q (v+x) = (single C b u t q).Q v + (single C b u t q).Q x + (single C b u t q).Qpol x v := by
    intro x v; simp only [Mark.Q,Mark.Qpol,map_add]; ring
  have key : ∀ x v, C x * toField (diag o v) + (1 + C v) * toField (pol (diag o) x v) + t x * (single C b u t q).Q v
      + t v * (single C b u t q).Qpol x v + u x * toField (diag q v) + u v * toField (pol (diag q) x v) =
      (tensorPol (fun v => ((toField (diag q v) • u + (single C b u t q).Q v • t + toField (diag o v) • C,toField (diag o v)) : Target d)) v x).2
      + ((tensorPol (fun v => ((toField (diag q v) • u + (single C b u t q).Q v • t + toField (diag o v) • C,toField (diag o v)) : Target d)) v x).1 v
      + (toField (diag q v) • u + (single C b u t q).Q v • t + toField (diag o v) • C) x) := by
    intro x v
    change _ = (toField (diag o (v+x)) - toField (diag o v) - toField (diag o x)) +
      (((toField (diag q (v+x)) * u v + (single C b u t q).Q (v+x) * t v + toField (diag o (v+x)) * C v)
        - (toField (diag q v) * u v + (single C b u t q).Q v * t v + toField (diag o v) * C v)
        - (toField (diag q x) * u v + (single C b u t q).Q x * t v + toField (diag o x) * C v))
      + (toField (diag q v) * u x + (single C b u t q).Q v * t x + toField (diag o v) * C x))
    rw [hQ]
    simp only [pol,map_sub,add_comm v x]
    ring
  constructor
  · intro h v x
    have := h x v
    exact (key x v).symm.trans this
  · intro h x v
    exact (key x v).trans (h v x)

/-- Jede Marke mit quadratischem q hat diese Form. -/
theorem exists_single (M : Mark d 1) (h : ∃ a, diag a = M.q) : ∃ C b u t q, M = single C b u t q := by
  obtain ⟨a,ha⟩ := h
  refine ⟨M.C,M.b,M.mu.flip (fromField 1),M.tau,a,Mark.ext rfl rfl rfl (LinearMap.ext fun v => LinearMap.ext fun w => ?_) ha.symm⟩
  rw [single_mu]
  change M.mu v w = M.mu v (fromField 1) * toField w
  have hw : w = toField w • fromField 1 := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (mul_one (w 0)).symm
  conv_lhs => rw [hw]
  rw [map_smul,smul_eq_mul,mul_comm]

/-- Das Gewicht hängt nur von `base` und q ab. -/
theorem single_slack (t : Covec d) (q : Coeffs d) :
    (single C b u t q).slack ⊔ LinearMap.range (changeCoeffs P 1 - LinearMap.id) = base P C u ⊔ Submodule.span F {q} := by
  have h1 : (single C b u t q).slack = (LinearMap.range (lineLinear C) ⊔ LinearMap.range (prodLin u)) ⊔ Submodule.span F {q} := by
    apply le_antisymm
    · rintro c ⟨U,n,h⟩
      have hU : ∀ w : Vec 1, U w = toField w * U (fromField 1) := by
        intro w
        have hw : w = toField w • fromField 1 := by
          funext i
          obtain rfl : i = 0 := Subsingleton.elim _ _
          exact (mul_one (w 0)).symm
        conv_lhs => rw [hw]
        rw [map_smul,smul_eq_mul]
      let e' := c + U (fromField 1) • q + lineForm C n
      have hd : ∀ v, toField (diag e' v) = toField (diag c v) + U (diag q v) + (n v + C v * n v) := by
        intro v
        have hs : diag (U (fromField 1) • q) v = U (fromField 1) • diag q v := by
          simp only [diag,bil,Pi.smul_apply,Finset.smul_sum]
          exact Finset.sum_congr rfl fun p _ => smul_comm _ _ _
        rw [Third.diag_add,Third.diag_add,lineForm_diag,hs,map_add,map_add,map_smul,toField_from,hU (diag q v),smul_eq_mul]
        ring
      have he : ∀ v, u v = 0 → toField (diag e' v) = 0 := by
        intro v hv
        rw [hd,h v ((single_still C b u t q v).mpr hv)]
        change U (diag q v) + n v + C v * n v + U (diag q v) + _ = 0
        linear_combination (U (diag q v) + n v + C v * n v) * two_eq
      obtain ⟨l,hl⟩ : ∃ l, prodLin u l = e' := by
        let D : Datum (Vec d) (Vec 1) := {
          sign := 0
          root := 0
          tau := 0
          mid := 0
          act := AddMonoidHom.mk' (fun v => ((single C b u t q).mu v).toAddMonoidHom) (fun v w => AddMonoidHom.ext fun z => by
            change (single C b u t q).mu (v+w) z = (single C b u t q).mu v z + (single C b u t q).mu w z
            rw [map_add]; rfl)
          form := 0
          top := 0 }
        obtain ⟨S,hS⟩ := D.vanish_act (scalarHom e') (fun v hv => by
          rw [scalar_diag]
          refine he v ?_
          have h3 : u v * toField (fromField 1) = 0 := hv (fromField 1)
          rwa [toField_from,mul_one] at h3)
        refine ⟨toField.comp (S.toZModLinearMap 2),Third.diag_injective (funext fun v => toField_inj ?_)⟩
        change toField (diag (productCol u _) v) = _
        rw [diag_productCol,toField_from]
        exact (hS v).symm
      have hc : c = lineForm C n + prodLin u l + U (fromField 1) • q := by
        rw [hl]
        change c = lineForm C n + (c + U (fromField 1) • q + lineForm C n) + U (fromField 1) • q
        have h5 : lineForm C n + (c + U (fromField 1) • q + lineForm C n) + U (fromField 1) • q =
          c + (lineForm C n + lineForm C n) + (U (fromField 1) • q + U (fromField 1) • q) := by abel
        rw [h5,coeff_twice,coeff_twice,add_zero,add_zero]
      rw [hc]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨n,rfl⟩ ⟨l,rfl⟩) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self q))
    · refine sup_le (sup_le ?_ ?_) ?_
      · rintro _ ⟨n,rfl⟩
        refine ⟨0,n,fun v _ => ?_⟩
        rw [lineLinear_apply,lineForm_diag,toField_from,LinearMap.zero_apply,zero_add]; rfl
      · rintro _ ⟨l,rfl⟩
        refine ⟨0,0,fun v hv => ?_⟩
        change toField (diag (productCol u l) v) = _
        rw [diag_productCol,toField_from,(single_still C b u t q v).mp hv]; simp
      · refine Submodule.span_le.mpr ?_
        rintro _ rfl
        refine ⟨toField,0,fun v _ => ?_⟩
        rw [LinearMap.zero_apply,mul_zero,add_zero,add_zero]; rfl
  rw [h1,base,sup_comm _ (LinearMap.range (changeCoeffs P 1 - LinearMap.id)),sup_assoc,sup_assoc,sup_assoc]

end Gruppen2048.Chain.Cell
