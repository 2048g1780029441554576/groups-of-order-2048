module

public import Gruppen2048.CubicSupportOrbit
public import Gruppen2048.CubicSupportFast

/-! Der Wert eines Vertreters der oberen Gruppe als endliche Rangsumme. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Layers Layers.Model Pairing Wide Wide.Three

theorem score_inv {d e h : ℕ} (A : Datum d e h) (P : First d) : score A P⁻¹ = score A P := by
  by_cases hg : ∃ g : A.stabilizer, g.val.1 = P
  · obtain ⟨g,rfl⟩ := hg
    have hi : (g⁻¹).val.1 = g.val.1⁻¹ := rfl
    rw [← hi,score_eq,score_eq,← Datum.fixed_pow,← Datum.fixed_pow,MulAction.fixedBy_inv]
  · rw [score_zero _ _ hg]
    refine score_zero _ _ ?_
    rintro ⟨g,hg'⟩
    exact hg ⟨g⁻¹,(congrArg (·⁻¹) hg').trans (inv_inv P)⟩

theorem parentScore_inv {d e : ℕ} {s : Family d e} (h : ℕ) (P : parent s) :
    parentScore h P⁻¹ = parentScore h P := by
  unfold parentScore
  exact Finset.sum_congr rfl fun U _ => score_inv _ _

variable {d e k m : ℕ}

/-- Das universelle Datum samt Gesetz und Quadrattafel. -/
structure Setup (s : Family d e) (k : ℕ) (D : Codes) (tab : ℕ → ℕ × ℕ) where
  T : Universal s k
  t : Vec d → Vec d → Carrier T.S
  u : (standardLayers T.S).Law T.B t
  over : Over u s
  mat : Matches s T.S T.B (fun x => t x x) D
  tab_eq : ∀ x < 2^d, tab x = D.tabGo d x

theorem setup {ps : Places} (hp : GoodPlaces d m ps) {s : Family d e} {rs : List ℕ}
    (hr : SolveRows hp s rs) (D : Codes) (w : ℕ)
    (h : baseOk d e k m ps (solveTable d ps) rs D w = true) :
    Nonempty (Setup s k D (tabAt e k w)) := by
  obtain ⟨T,t,u,hu,H,ht⟩ := base_sound hp hr D w h
  exact ⟨⟨T,t,u,hu,H,ht⟩⟩

namespace Setup

variable {s : Family d e} {D : Codes} {tab : ℕ → ℕ × ℕ} (M : Setup s k D tab)

def Good (P : First d) (Y : First k) : Prop :=
  P ∈ fixer M.u s ∧ ∃ Q, Acts s M.T.S M.T.B P Q Y

variable {M}

theorem Good.mul {P P' : First d} {Y Y' : First k} (h : M.Good P Y) (h' : M.Good P' Y') :
    M.Good (P*P') (Y*Y') := by
  obtain ⟨h1,Q,a1,a2,a3⟩ := h
  obtain ⟨h1',Q',b1,b2,b3⟩ := h'
  refine ⟨Subgroup.mul_mem _ h1 h1',Q*Q',fun x => ?_,fun v => ?_,fun x v => ?_⟩
  · change Q (Q' (quad s x)) = quad s (P (P' x)); rw [b1,a1]
  · change Y (Y' (M.T.S v)) = M.T.S (Q (Q' v)); rw [b2,a2]
  · change Y (Y' (M.T.B x v)) = M.T.B (P (P' x)) (Q (Q' v)); rw [b3,a3]

theorem Good.one : M.Good 1 1 :=
  ⟨Subgroup.one_mem _,1,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem Good.parent {P : First d} {Y : First k} (h : M.Good P Y) : P ∈ parent s :=
  let ⟨_,Q,a,_⟩ := h
  (parent_iff s P).mpr ⟨Q,a⟩

end Setup

/-! ### Invertierbare Matrizen und ihre Wirkung auf Codes -/

def matOk (d : ℕ) (cs : List ℕ) : Bool := decide (GoodMatrix d cs)

theorem mat_ok {cs : List ℕ} (h : matOk d cs = true) : Encodes (decode d cs) cs :=
  decode_encodes (of_decide_eq_true h)

def dualOk (k : ℕ) (yc ys : List ℕ) : Bool :=
  Nat.beq ys.length k && ys.all (fun y => Nat.blt y (2^k)) &&
  (List.range k).all fun i => Nat.beq (applyBits (transpose k yc) ys[i]!) (2^i)

theorem form_unit (w : ℕ) (j : Fin k) : form k w (unit j) = unpack k w j := formMap_unit _ _

theorem form_comp {Y : First k} {yc : List ℕ} (hY : Encodes Y yc) (w : ℕ) :
    (form k w).comp Y.toLinearMap = form k (applyBits (transpose k yc) w) := by
  apply lift_hom_ext
  intro j
  rw [← Interval.unit_single_id,LinearMap.comp_apply,form_unit,LinearEquiv.coe_toLinearMap,hY.2.2]
  rw [unpack_applyBits (n := k) (by simp [transpose])]
  conv_lhs => rw [← vec_units (unpack k yc[j.val]!),map_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val < (List.range k).length := by simp
  rw [map_smul,form_unit,Pi.smul_apply,transpose,map_bang _ hi,
    show (List.range k)[i.val]! = i.val by simp,row_bit hY.1]
  exact mul_comm _ _

theorem applyBits_bound {cs : List ℕ} (h : ∀ x ∈ cs, x < 2^k) (w : ℕ) : applyBits cs w < 2^k :=
  applyBits_lt h w

theorem moved_inv {s : Family d e} {D : Codes} {tab : ℕ → ℕ × ℕ} (M : Setup s k D tab)
    {P : First d} {Y : First k} (h : M.Good P Y) {yc ys : List ℕ} (hY : Encodes Y yc)
    (hd : dualOk k yc ys = true) : Moved M.T P⁻¹ ys := by
  obtain ⟨_,Q,a1,a2,a3⟩ := h
  obtain ⟨h1,h3⟩ := Bool.and_eq_true_iff.mp hd
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h1
  have hl := Nat.beq_eq.mp h1
  have hb : ∀ y ∈ ys, y < 2^k := fun y hy => Nat.blt_eq.mp (List.all_eq_true.mp h2 y hy)
  have hP (x : Vec d) : P (P⁻¹ x) = x := P.apply_symm_apply x
  refine ⟨Q⁻¹,Y⁻¹,fun x => ?_,fun v => ?_,fun x v => ?_,fun w hw => ⟨applyBits_bound hb w,?_⟩⟩
  · apply Q.injective
    change Q (Q.symm _) = _
    rw [Q.apply_symm_apply,a1,hP]
  · apply Y.injective
    change Y (Y.symm _) = Y (M.T.S (Q.symm v))
    rw [Y.apply_symm_apply,a2,Q.apply_symm_apply]
  · apply Y.injective
    change Y (Y.symm _) = Y (M.T.B _ (Q.symm v))
    rw [Y.apply_symm_apply,a3,Q.apply_symm_apply,hP]
  · have hw2 : applyBits (transpose k yc) (applyBits ys w) = w := by
      have ht : ∀ x ∈ transpose k yc, x < 2^k := by
        intro x hx
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        unfold row
        exact lt_of_lt_of_eq (pack_bound _ yc) (congrArg (fun k : ℕ => 2^k) hY.1)
      apply unpack_inj (k := k) (applyBits_bound ht _) hw
      have hlin (x : ℕ) : unpack k (applyBits (transpose k yc) x) =
          ∑ i : Fin k, unpack k x i • unpack k (transpose k yc)[i.val]! :=
        unpack_applyBits (by simp [transpose]) x
      let L : Vec k →ₗ[F] Vec k := liftCombine fun i => unpack k (transpose k yc)[i.val]!
      have hL (x : ℕ) : unpack k (applyBits (transpose k yc) x) = L (unpack k x) := hlin x
      rw [hL,unpack_applyBits (n := k) hl,map_sum]
      conv_rhs => rw [← vec_units (unpack k w)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,← hL,Nat.beq_eq.mp (List.all_eq_true.mp h3 i.val (List.mem_range.mpr i.isLt)),
        deltaWords_unpack_pow]
    have := form_comp hY (applyBits ys w)
    rw [hw2] at this
    rw [← this]
    refine LinearMap.ext fun v => ?_
    change form k _ (Y (Y.symm v)) = _
    rw [Y.apply_symm_apply]

/-! ### Summe über die Ebenen -/

abbrev Mots := List ((ℕ × ℕ) × ℕ)

def motsOk (d e k : ℕ) (ps : Places) (rs ss : List ℕ) (bs : List (List ℕ)) (ms : Mots) : Bool :=
  decide (ms.map Prod.fst = planeList k) &&
  ms.all fun x => decide (digits 42 24 x.2 = motions d e 2 21 ps rs
    (ss.map (applyBits (quotCols k x.1))) (bs.map (List.map (applyBits (quotCols k x.1)))))

def term (ys : List ℕ) (x : (ℕ × ℕ) × ℕ) : List (ℕ × ℕ × ℕ) :=
  (fun u v => if u = 0 ∨ v = 0 then [] else
    [(u % 2 + 2^21 * (v % 2),u / 2 + 2^21 * (v / 2),x.2)])
      (zcode x.1 (applyBits ys x.1.1)) (zcode x.1 (applyBits ys x.1.2))

def terms (ys : List ℕ) (ms : Mots) : List (ℕ × ℕ × ℕ) := ms.flatMap (term ys)

def quickSum (o f : ℕ) (xs : List (ℕ × ℕ × ℕ)) : ℕ := (xs.map (quick o f)).sum

theorem parent_quick {s : Family d e} {D : Codes} {tab : ℕ → ℕ × ℕ} (M : Setup s k D tab)
    {ps : Places} (hp : GoodPlaces d 21 ps) {rs : List ℕ} (hr : SolveRows hp s rs)
    {ms : Mots} (hm : motsOk d e k ps rs D.ss D.bs ms = true)
    {P : First d} {Y : First k} (h : M.Good P Y) {pc yc ys : List ℕ} (hP : Encodes P pc)
    (hY : Encodes Y yc) (hd : dualOk k yc ys = true) {f : ℕ}
    (hf : f = packList 42 (coeffWords ps (transpose d pc))) :
    parentScore 2 ⟨P,h.parent⟩ = quickSum (ones 42 66) f (terms ys ms) := by
  obtain ⟨m1,m2⟩ := Bool.and_eq_true_iff.mp hm
  have hmap : ms.map Prod.fst = planeList k := of_decide_eq_true m1
  rw [← parentScore_inv,M.T.parentScore_planes]
  classical
  refine (congrArg (fun l => (List.map (fun p => if hp : p ∈ planeList k then
    score (M.T.model hp) P⁻¹ else 0) l).sum) hmap.symm).trans ?_
  rw [List.map_map,quickSum,terms,List.map_flatMap,flat_sum]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  have hxp : x.1 ∈ planeList k := hmap ▸ List.mem_map_of_mem hx
  change (if hp : x.1 ∈ planeList k then score (M.T.model hp) P⁻¹ else 0) = _
  rw [dite_eq_left hxp,score_model M.T hxp hp hr M.mat.hS.len M.mat.hB.len
    (fun y hy => by
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
      have := M.mat.hB.row ⟨i,lt_of_lt_of_eq hi M.mat.hB.len⟩
      rwa [getElem!_pos D.bs i hi] at this)
    M.mat.hS.eq M.mat.hB.eq M.u M.over (Subgroup.inv_mem _ h.1) (transpose_dual hP)
    (moved_inv M h hY hd)]
  have hdig : digits 42 24 x.2 = _ := of_decide_eq_true (List.all_eq_true.mp m2 x hx)
  unfold value term
  dsimp only
  have hu := zcode_lt x.1 (applyBits ys x.1.1)
  have hv := zcode_lt x.1 (applyBits ys x.1.2)
  generalize zcode x.1 (applyBits ys x.1.1) = u at hu ⊢
  generalize zcode x.1 (applyBits ys x.1.2) = v at hv ⊢
  split_ifs with hz
  · rfl
  · have hq := quick_eq hp hf hdig (z0 := u % 2 + 2 * (v % 2)) (z1 := u / 2 + 2 * (v / 2))
      (by omega) (by omega)
    rw [show (u % 2 + 2 * (v % 2)) % 2 = u % 2 by omega,
      show (u % 2 + 2 * (v % 2)) / 2 = v % 2 by omega,
      show (u / 2 + 2 * (v / 2)) % 2 = u / 2 by omega,
      show (u / 2 + 2 * (v / 2)) / 2 = v / 2 by omega] at hq
    rw [List.map_singleton,List.sum_singleton,hq]
    rfl

#print axioms parent_quick

end Gruppen2048.Binary.Third.Support
