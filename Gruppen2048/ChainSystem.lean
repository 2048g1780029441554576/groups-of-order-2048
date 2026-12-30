module

public import Gruppen2048.ChainFix
public import Gruppen2048.ChainCell

/-! # Das lineare System zu festen Marken und seine gepackten Spalten -/

@[expose] public section

namespace Gruppen2048.Chain.Cell

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold

variable {d m : ℕ}

/-- Koeffizienten c mit festem Zielwert b. -/
def fill (b : Target d) : Coeffs d →ₗ[F] ArrayQ d where
  toFun c p := toField (c p) • b
  map_add' a c := funext fun p => by
    change toField (a p + c p) • b = _
    rw [map_add,add_smul]; rfl
  map_smul' t c := funext fun p => by
    change toField (t • c p) • b = _
    rw [map_smul,smul_eq_mul,mul_smul]; rfl

theorem fill_expand (b : Target d) (c : Coeffs d) (x : Vec d) :
    expand (fill b c) x = toField (diag c x) • b := by
  simp only [expand,fill,diag,bil,map_sum,map_smul,Finset.sum_smul,smul_eq_mul,mul_smul]
  rfl

theorem fill_target (a b : Target d) (c : Coeffs d) : fill (a+b) c = fill a c + fill b c :=
  funext fun _ => smul_add _ _ _

abbrev Small (d : ℕ) := Coeffs d × Covec d × F
abbrev Big (d : ℕ) := Small d × Coeffs d
abbrev Out (d : ℕ) := Laws d × (Coeffs d × Covec d)

variable (P : First d) (C b u : Covec d)

def moveForm : Covec d →ₗ[F] Covec d where
  toFun := pullForm P
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Der Anteil von q. -/
noncomputable def partQ : Coeffs d →ₗ[F] Out d :=
  LinearMap.prod ((lawMap d).comp (fill (u,0))) (LinearMap.prod (LinearMap.id + changeCoeffs P 1) 0)

noncomputable def fillTau : Covec d →ₗ[F] ArrayQ d where
  toFun t := fill (t,0) (lineForm C b)
  map_add' s t := by
    rw [← fill_target,Prod.mk_add_mk,add_zero]
  map_smul' a t := funext fun p => by
    change toField (lineForm C b p) • ((a • t,0) : Target d) = a • (toField (lineForm C b p) • ((t,0) : Target d))
    rw [smul_comm a,Prod.smul_mk a,smul_zero]

noncomputable def partTau : Covec d →ₗ[F] Out d :=
  LinearMap.prod ((lawMap d).comp (fillTau C b)) (LinearMap.prod 0 (LinearMap.id + moveForm P))

noncomputable def partX : F →ₗ[F] Out d := LinearMap.toSpanSingleton F _ (0,(lineForm C b,u))

noncomputable def partO : Coeffs d →ₗ[F] Out d := LinearMap.prod ((lawMap d).comp (fill (C,1))) 0

/-- Das ganze System. -/
noncomputable def system : Big d →ₗ[F] Out d :=
  LinearMap.coprod (LinearMap.coprod (partQ P u) (LinearMap.coprod (partTau P C b) (partX C b u))) (partO C)

theorem system_apply (q o : Coeffs d) (t : Covec d) (x : F) :
    system P C b u ((q,t,x),o) =
      (lawMap d (fill (u,0) q + fill (t,0) (lineForm C b) + fill (C,1) o),
        (q + changeCoeffs P 1 q + x • lineForm C b,t + pullForm P t + x • u)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change lawMap d (fill (u,0) q) + (lawMap d (fill (t,0) (lineForm C b)) + x • 0) + lawMap d (fill (C,1) o) = _
    rw [smul_zero,add_zero,map_add,map_add]
  · change q + changeCoeffs P 1 q + (0 + x • lineForm C b) + 0 = _
    rw [zero_add,add_zero]
  · change 0 + (t + pullForm P t + x • u) + 0 = _
    rw [zero_add,add_zero]

/-! ## Gepackte Spalten -/

def covecCodec (d : ℕ) : Covec d →ₗ[F] Vec d where
  toFun l i := l (unit i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem covecCodec_injective (d : ℕ) : Function.Injective (covecCodec d) := by
  intro a b h
  rw [covec_eq_sum a,covec_eq_sum b]
  exact Finset.sum_congr rfl fun i _ => congrArg (· • coordForm i) (congrFun h i)

theorem covecCodec_code (l : Covec d) : unpack d (covecCode l) = covecCodec d l :=
  funext fun i => covec_unpack l i

variable {ps : Places} {ts : List Test} {gs fs : List ℕ}

noncomputable def outCodec (hp : GoodPlaces d m ps) (ts : List Test) : Out d →ₗ[F] Vec (ts.length + (m+d)) :=
  catMap (readLaw d ts) (catMap (coeffCodec hp).toLinearMap (covecCodec d))

theorem outCodec_injective (hp : GoodPlaces d m ps) (ht : Covers d ts) : Function.Injective (outCodec hp ts) :=
  catMap_injective _ _ (readLaw_injective ht) (catMap_injective _ _ (coeffCodec hp).injective (covecCodec_injective d))

theorem target_low (l : Covec d) : unpack (d+1) (covecCode l) = targetMap d (l,0) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [targetMap_hi]
    change (if (covecCode l).testBit d then (1:F) else 0) = 0
    rw [Nat.testBit_lt_two_pow (covec_bound l)]; rfl
  · rw [targetMap_lo]; exact covec_unpack l j

theorem target_high : unpack (d+1) (2^d) = targetMap d ((0,1) : Target d) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [targetMap_hi]
    change (if (2^d).testBit d then (1:F) else 0) = 1
    rw [Nat.testBit_two_pow_self]; rfl
  · rw [targetMap_lo]
    change (if (2^d).testBit j.val then (1:F) else 0) = 0
    rw [Nat.testBit_two_pow_of_ne (by have := j.isLt; omega)]; rfl

theorem target_one (l : Covec d) : unpack (d+1) (covecCode l ^^^ 2^d) = targetMap d (l,1) := by
  rw [unpack_xor,target_low,target_high,← map_add]
  congr 1
  exact Prod.ext (add_zero l) (zero_add 1)

theorem table_entry (hp : GoodPlaces d m ps) (ts : List Test) (p : Fin m) {b : Target d} {w : ℕ}
    (hw : unpack (d+1) w = targetMap d b) :
    unpack ts.length (table d m ps ts w)[p.val]! = readLaw d ts (lawMap d (fill b ((coeffCodec hp).symm (unit p)))) := by
  have hi : p.val < (List.range m).length := by rw [List.length_range]; exact p.isLt
  have hr : (List.range m)[p.val]! = p.val := by rw [getElem!_pos (List.range m) p.val hi,List.getElem_range]
  rw [table,map_bang _ hi,hr]
  refine bitLaw_ok hp ts p hw _ fun t => ?_
  change toField ((coeffCodec hp).symm (unit p) t) • b = _
  rw [coeffCodec_symm_apply,toField_from]
  change (if p = (placesEquiv hp).symm t then (1:F) else 0) • b = _
  by_cases h : t = placesEquiv hp p
  · rw [ite_eq_left h,h,Equiv.symm_apply_apply,ite_eq_left rfl,one_smul]
  · rw [ite_eq_right h,ite_eq_right (fun e => h (by rw [e,Equiv.apply_symm_apply])),zero_smul]

theorem table_apply (hp : GoodPlaces d m ps) (ts : List Test) {b : Target d} {w x : ℕ} {c : Coeffs d}
    (hw : unpack (d+1) w = targetMap d b) (hx : unpack m x = coeffCodec hp c) :
    unpack ts.length (applyBits (table d m ps ts w) x) = readLaw d ts (lawMap d (fill b c)) := by
  have hl : (table d m ps ts w).length = m := by rw [table,List.length_map,List.length_range]
  rw [unpack_applyBits hl,hx]
  let f : Coeffs d →ₗ[F] Vec ts.length := (readLaw d ts).comp ((lawMap d).comp (fill b))
  change _ = f c
  have hc : c = ∑ p : Fin m, coeffCodec hp c p • (coeffCodec hp).symm (unit p) := (sum_coord_unit (coeffCodec hp) c).symm
  conv_rhs => rw [hc,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul,table_entry hp ts p hw]; rfl

theorem cat_zero {n x : ℕ} (hx : x < 2^n) : x = catBits n x 0 := by
  rw [catBits,Nat.mod_eq_of_lt hx,Nat.zero_shiftLeft,Nat.xor_zero]

theorem coeff_act (hp : GoodPlaces d m ps) (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs) {x : ℕ} {c : Coeffs d}
    (hx : unpack m x = coeffCodec hp c) : unpack m (applyBits fs x) = coeffCodec hp (changeCoeffs P 1 c) := by
  rw [unpack_applyBits hf.1,hx]
  let f : Coeffs d →ₗ[F] Vec m := (coeffCodec hp).toLinearMap.comp (changeCoeffs P 1)
  change _ = f c
  have hc : c = ∑ p : Fin m, coeffCodec hp c p • (coeffCodec hp).symm (unit p) := (sum_coord_unit (coeffCodec hp) c).symm
  conv_rhs => rw [hc,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul]; exact congrArg _ (hf.2.2 p).symm

theorem qWord_ok (hp : GoodPlaces d m ps) (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs) {x : ℕ} {c : Coeffs d}
    (hb : x < 2^m) (hx : unpack m x = coeffCodec hp c) :
    unpack (ts.length + (m+d)) (qWord ts.length (table d m ps ts (covecCode u)) fs x) =
      outCodec hp ts (partQ P u c) := by
  refine unpack_cat _ _ (table_apply hp ts (target_low u) hx) ?_
  rw [cat_zero (Nat.xor_lt_two_pow hb (applyBits_lt hf.2.1 x))]
  refine unpack_cat _ _ ?_ ?_
  · rw [unpack_xor,hx,coeff_act P hp hf hx]
    exact (map_add (coeffCodec hp) _ _).symm
  · rw [unpack_zero]; exact (map_zero (covecCodec d)).symm

theorem tauWord_ok (hp : GoodPlaces d m ps) (hg : DualColumns P gs) (i : Fin d) :
    unpack (ts.length + (m+d)) (catBits ts.length (applyBits (table d m ps ts (2^i.val)) (lineWord ps (covecCode C) (covecCode b)))
      ((2^i.val ^^^ applyBits gs (2^i.val)) <<< m)) = outCodec hp ts (partTau P C b (coordForm i)) := by
  have hc : 2^i.val = covecCode (coordForm i) := (covec_coord i).symm
  rw [hc]
  refine unpack_cat _ _ (table_apply hp ts (target_low _) (lineWord_eq hp C b)) ?_
  have e : ((covecCode (coordForm i) ^^^ applyBits gs (covecCode (coordForm i))) <<< m) =
      catBits m 0 (covecCode (coordForm i) ^^^ applyBits gs (covecCode (coordForm i))) := by
    rw [catBits,Nat.zero_mod,Nat.zero_xor]
  rw [e]
  refine unpack_cat _ _ ?_ ?_
  · rw [unpack_zero]; exact (map_zero (coeffCodec hp)).symm
  · rw [hg.apply,← covec_add,covecCodec_code]; rfl

theorem oWord_ok (hp : GoodPlaces d m ps) (p : Fin m) :
    unpack (ts.length + (m+d)) (table d m ps ts (covecCode C ^^^ 2^d))[p.val]! =
      outCodec hp ts (partO C ((coeffCodec hp).symm (unit p))) := by
  have hb : (table d m ps ts (covecCode C ^^^ 2^d))[p.val]! < 2^ts.length := by
    have hi : p.val < (List.range m).length := by rw [List.length_range]; exact p.isLt
    rw [table,map_bang _ hi]
    exact pack_bound _ _
  rw [cat_zero hb]
  refine unpack_cat _ _ (table_entry hp ts p (target_one C)) ?_
  rw [unpack_zero]
  exact (map_zero (catMap (coeffCodec hp).toLinearMap (covecCodec d))).symm

theorem xWord_ok (hp : GoodPlaces d m ps) :
    unpack (ts.length + (m+d)) ((lineWord ps (covecCode C) (covecCode b) ^^^ (covecCode u <<< m)) <<< ts.length) =
      outCodec hp ts (partX C b u 1) := by
  have e : ((lineWord ps (covecCode C) (covecCode b) ^^^ (covecCode u <<< m)) <<< ts.length) =
      catBits ts.length 0 (catBits m (lineWord ps (covecCode C) (covecCode b)) (covecCode u)) := by
    rw [catBits,Nat.zero_mod,Nat.zero_xor,catBits,Nat.mod_eq_of_lt (lineWord_bound hp _ _)]
  have h1 : partX C b u 1 = (0,(lineForm C b,u)) := one_smul F _
  rw [e,h1]
  refine unpack_cat _ _ ?_ (unpack_cat _ _ (lineWord_eq hp C b) (covecCodec_code u))
  rw [unpack_zero,map_zero]

/-- Der Rang der gepackten Spalten ist der Rang des Systems auf q ∈ E. -/
theorem system_rank (hp : GoodPlaces d m ps) (ht : Covers d ts) (hg : DualColumns P gs)
    (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs) (E : Submodule F (Coeffs d)) (ws : List ℕ)
    (hb : ∀ w ∈ ws, w < 2^m) (hE : E = Submodule.span F (vectors (coeffCodec hp) ws)) :
    boundedRank (ts.length + (m+d)) (ws.map (qWord ts.length (table d m ps ts (covecCode u)) fs) ++
      restWords d m ps ts gs (covecCode C) (covecCode b) (covecCode u)) =
    Module.finrank F (((E.prod (⊤ : Submodule F (Covec d × F))).prod (⊤ : Submodule F (Coeffs d))).map (system P C b u)) := by
  refine boundedRank_of_span (outCodec hp ts) (outCodec_injective hp ht) _ _ ?_
  let e := outCodec hp ts
  let f1 := partQ P u
  let f2 := partTau P C b
  let f3 := partX C b u
  let f4 := partO C
  have hmap : ((E.prod (⊤ : Submodule F (Covec d × F))).prod (⊤ : Submodule F (Coeffs d))).map (system P C b u) =
      (E.map f1 ⊔ (LinearMap.range f2 ⊔ LinearMap.range f3)) ⊔ LinearMap.range f4 := by
    ext y
    simp only [Submodule.mem_sup,Submodule.mem_map,LinearMap.mem_range]
    constructor
    · rintro ⟨⟨⟨q,t,x⟩,o⟩,⟨⟨h1,_⟩,_⟩,rfl⟩
      exact ⟨_,⟨_,⟨q,h1,rfl⟩,_,⟨_,⟨t,rfl⟩,_,⟨x,rfl⟩,rfl⟩,rfl⟩,_,⟨o,rfl⟩,rfl⟩
    · rintro ⟨_,⟨_,⟨q,h1,rfl⟩,_,⟨_,⟨t,rfl⟩,_,⟨x,rfl⟩,rfl⟩,rfl⟩,_,⟨o,rfl⟩,rfl⟩
      exact ⟨((q,t,x),o),⟨⟨h1,trivial⟩,trivial⟩,rfl⟩
  have s1 : Submodule.span F (values (ts.length + (m+d)) (ws.map (qWord ts.length (table d m ps ts (covecCode u)) fs))) =
      (E.map f1).map e := by
    rw [hE,Submodule.map_span,Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_,hx,rfl⟩
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
      let c := (coeffCodec hp).symm (unpack m w)
      have hc : unpack m w = coeffCodec hp c := ((coeffCodec hp).apply_symm_apply _).symm
      exact ⟨f1 c,⟨c,⟨w,hw,hc.symm⟩,rfl⟩,(qWord_ok P u hp hf (hb w hw) hc).symm⟩
    · rintro ⟨_,⟨c,⟨w,hw,hc⟩,rfl⟩,rfl⟩
      exact ⟨_,List.mem_map.mpr ⟨w,hw,rfl⟩,qWord_ok P u hp hf (hb w hw) hc.symm⟩
  have s2 : Submodule.span F (values (ts.length + (m+d)) ((List.range d).map (fun i =>
      catBits ts.length (applyBits (table d m ps ts (2^i)) (lineWord ps (covecCode C) (covecCode b)))
        ((2^i ^^^ applyBits gs (2^i)) <<< m)))) = (LinearMap.range f2).map e := by
    have ht : (⊤ : Submodule F (Covec d)) = Submodule.span F (Set.range (coordForm (d := d))) := by
      refine (eq_top_iff.mpr fun l _ => ?_).symm
      rw [covec_eq_sum l]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    rw [LinearMap.range_eq_map,ht,Submodule.map_span,Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_,hx,rfl⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact ⟨_,⟨_,⟨⟨i,List.mem_range.mp hi⟩,rfl⟩,rfl⟩,(tauWord_ok P C b hp hg ⟨i,List.mem_range.mp hi⟩).symm⟩
    · rintro ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩
      exact ⟨_,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩,tauWord_ok P C b hp hg i⟩
  have s4 : Submodule.span F (values (ts.length + (m+d)) (table d m ps ts (covecCode C ^^^ 2^d))) = (LinearMap.range f4).map e := by
    have ht : (⊤ : Submodule F (Coeffs d)) = Submodule.span F (Set.range fun p : Fin m => (coeffCodec hp).symm (unit p)) := by
      refine (eq_top_iff.mpr fun c _ => ?_).symm
      rw [← sum_coord_unit (coeffCodec hp) c]
      exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p,rfl⟩)
    rw [LinearMap.range_eq_map,ht,Submodule.map_span,Submodule.map_span]
    congr 1
    have hl : (table d m ps ts (covecCode C ^^^ 2^d)).length = m := by rw [table,List.length_map,List.length_range]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
      have := oWord_ok (ts := ts) C hp ⟨i,hl ▸ hi⟩
      rw [getElem!_pos (table d m ps ts (covecCode C ^^^ 2^d)) _ hi] at this
      exact ⟨_,⟨_,⟨⟨i,hl ▸ hi⟩,rfl⟩,rfl⟩,this.symm⟩
    · rintro ⟨_,⟨_,⟨p,rfl⟩,rfl⟩,rfl⟩
      have hi : p.val < (table d m ps ts (covecCode C ^^^ 2^d)).length := hl.symm ▸ p.isLt
      refine ⟨_,List.getElem_mem hi,?_⟩
      have := oWord_ok (ts := ts) C hp p
      rwa [getElem!_pos (table d m ps ts (covecCode C ^^^ 2^d)) _ hi] at this
  have s3 : Submodule.span F (values (ts.length + (m+d)) [(lineWord ps (covecCode C) (covecCode b) ^^^ (covecCode u <<< m)) <<< ts.length]) =
      (LinearMap.range f3).map e := by
    have h1 : LinearMap.range f3 = Submodule.span F {partX C b u 1} := by
      change LinearMap.range (LinearMap.toSpanSingleton F _ _) = _
      rw [LinearMap.range_toSpanSingleton]
      congr 2; exact (one_smul F _).symm
    rw [h1,Submodule.map_span,Set.image_singleton,← xWord_ok (ts := ts) C b u hp]
    congr 1
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [List.mem_singleton.mp hx]; rfl
    · intro h
      exact ⟨_,List.mem_singleton_self _,(Set.mem_singleton_iff.mp h).symm⟩
  rw [hmap,restWords,values_append,values_append,values_append,Submodule.span_union,Submodule.span_union,Submodule.span_union,
    s1,s2,s3,s4,Submodule.map_sup,Submodule.map_sup,Submodule.map_sup]
  rw [sup_assoc,sup_assoc,sup_comm (Submodule.map e (LinearMap.range f4))]

end Gruppen2048.Chain.Cell
