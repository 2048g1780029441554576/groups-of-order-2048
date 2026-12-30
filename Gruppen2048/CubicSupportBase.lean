module

public import Gruppen2048.CubicSupportFix
public import Gruppen2048.CubicWideThreeMove

/-! Prüfbare Daten eines Elternteils und seiner Basiswechsel. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Layers Layers.Model Pairing Wide

variable {d e k m : ℕ} {ps : Places}

/-- Auswertung eines Koeffizientenvektors an der Stelle `x`. -/
noncomputable def ev (hp : GoodPlaces d m ps) (x : Vec d) : Vec m →ₗ[F] F where
  toFun v := toField (diag ((coeffCodec hp).symm v) x)
  map_add' v w := by
    rw [map_add,diag,bil]
    simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib,map_add]
    rfl
  map_smul' c v := by
    rcases scalar_cases c with rfl | rfl
    · simp [diag,bil]
    · simp

theorem ev_eq (hp : GoodPlaces d m ps) (x : Vec d) (v : Vec m) :
    ev hp x v = toField (diag ((coeffCodec hp).symm v) x) := rfl

theorem quad_ev (hp : GoodPlaces d m ps) {s : Family d e} {rs : List ℕ}
    (hr : SolveRows hp s rs) (x : Vec d) (i : Fin e) :
    quad s x i = ev hp x (unpack m rs[i.val]!) := by
  rw [ev_eq,quad,cross,diag,bil,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul,Pi.smul_apply]
  congr 1
  rw [coeffCodec_symm_apply,hr.2,Equiv.apply_symm_apply]
  rfl

theorem ev_pull (hp : GoodPlaces d m ps) {P : First d} {pc : List ℕ} (hP : Encodes P pc)
    (x : Vec d) (w : ℕ) :
    ev hp x (unpack m (applyBits (coeffWords ps (transpose d pc)) w)) =
      ev hp (P x) (unpack m w) := by
  have hc := coeffWords_ok hp (transpose_dual hP)
  have hw : unpack m (applyBits (coeffWords ps (transpose d pc)) w) =
      coeffCodec hp (changeCoeffs P⁻¹ 1 ((coeffCodec hp).symm (unpack m w))) := by
    rw [unpack_applyBits (n := m) hc.1]
    simp only [← hc.2.2,← map_smul,← map_sum]
    rw [vec_units]
  rw [hw,ev_eq,ev_eq,LinearEquiv.symm_apply_apply]
  exact congrArg toField (changeColumns_apply P⁻¹ 1 ((coeffCodec hp).symm (unpack m w)) x)

theorem row_bit {n : ℕ} {cs : List ℕ} (hl : cs.length = n) (i : ℕ) (j : Fin n) :
    unpack n (row cs i) j = if (cs[j.val]!).testBit i then 1 else 0 := by
  rw [row,unpack,pack_bit _ (lt_of_lt_of_eq j.isLt hl.symm)]

def quadOk (e : ℕ) (fs rs rs' qc : List ℕ) : Bool :=
  (List.range e).all fun i => Nat.beq (applyBits fs rs'[i]!) (applyBits rs (row qc i))

theorem quad_ok (hp : GoodPlaces d m ps) {s s' : Family d e} {rs rs' : List ℕ}
    (hr : SolveRows hp s rs) (hr' : SolveRows hp s' rs') {P : First d} {pc qc : List ℕ}
    (hP : Encodes P pc) {Q : First e} (hQ : Encodes Q qc)
    (hok : quadOk e (coeffWords ps (transpose d pc)) rs rs' qc = true) (x : Vec d) :
    Q (quad s x) = quad s' (P x) := by
  funext i
  rw [quad_ev hp hr',← ev_pull hp hP,
    Nat.beq_eq.mp (List.all_eq_true.mp hok i.val (List.mem_range.mpr i.isLt)),
    unpack_applyBits (n := e) hr.1,map_sum]
  conv_lhs => rw [← vec_units (quad s x),map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,Pi.smul_apply,← quad_ev hp hr,hQ.2.2,row_bit hQ.1]
  exact mul_comm _ _

/-- Vollständige Prüfung eines Basiswechsels. -/
def moveOk (D : Codes) (d e k : ℕ) (rs : List ℕ) (tab : ℕ → ℕ × ℕ) (fs : List ℕ) (M : Move) : Bool :=
  quadOk e fs rs rs M.qc &&
  (List.range e).all (fun j => Nat.beq (applyBits M.yc D.ss[j]!) (applyBits D.ss M.qc[j]!)) &&
  (List.range d).all (fun l => (List.range e).all fun j =>
    Nat.beq (applyBits M.yc (D.bs[l]!)[j]!) (bil2 D.bs M.pc[l]! M.qc[j]!)) &&
  D.pointsOk d e tab M

/-- Die drei Schichtwirkungen eines Basiswechsels. -/
def Acts (s : Family d e) (S : Vec e →ₗ[F] Vec k) (B : ActionData d e k)
    (P : First d) (Q : First e) (Y : First k) : Prop :=
  (∀ x, Q (quad s x) = quad s (P x)) ∧ (∀ v, Y (S v) = S (Q v)) ∧
    ∀ x v, Y (B x v) = B (P x) (Q v)

section Move

variable {s : Family d e} {S : Vec e →ₗ[F] Vec k} {B : ActionData d e k} {D : Codes}
    {t : Vec d → Vec d → Carrier S} {rs : List ℕ}

theorem moveOk_sound (hp : GoodPlaces d m ps) (hr : SolveRows hp s rs)
    (u : (standardLayers S).Law B t) (hu : Over u s)
    (H : Matches s S B (fun x => t x x) D) (tab : ℕ → ℕ × ℕ)
    (htab : ∀ x < 2^d, tab x = D.tabGo d x) (M : Move) {P : First d} {Q : First e} {Y : First k}
    (hP : Encodes P M.pc) (hQ : Encodes Q M.qc) (hY : Encodes Y M.yc)
    (hok : moveOk D d e k rs tab (coeffWords ps (transpose d M.pc)) M = true) :
    P ∈ fixer u s ∧ Acts s S B P Q Y := by
  simp only [moveOk,Bool.and_eq_true] at hok
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hok
  have a1 := quad_ok hp hr hr hP hQ h1
  have a2 (v : Vec e) : Y (S v) = S (Q v) := by
    have : Y.toLinearMap.comp S = S.comp Q.toLinearMap := by
      apply lift_hom_ext
      intro j
      rw [← Interval.unit_single_id]
      have hh := congrArg (unpack k) (Nat.beq_eq.mp
        (List.all_eq_true.mp h2 j.val (List.mem_range.mpr j.isLt)))
      rw [hY.apply,H.hS.apply,← hQ.2.2,← H.hS.eq] at hh
      exact hh
    exact LinearMap.congr_fun this v
  have a3 (x : Vec d) (v : Vec e) : Y (B x v) = B (P x) (Q v) := by
    let b1 : Vec d →ₗ[F] Vec e →ₗ[F] Vec k := B.compr₂ Y.toLinearMap
    let b2 : Vec d →ₗ[F] Vec e →ₗ[F] Vec k := B.compl₁₂ P.toLinearMap Q.toLinearMap
    have : b1 = b2 := by
      apply lift_hom_ext
      intro l
      apply lift_hom_ext
      intro j
      rw [← Interval.unit_single_id,← Interval.unit_single_id]
      have hh := congrArg (unpack k) (Nat.beq_eq.mp (List.all_eq_true.mp
        (List.all_eq_true.mp h3 l.val (List.mem_range.mpr l.isLt)) j.val
          (List.mem_range.mpr j.isLt)))
      rw [hY.apply,H.hB.apply,← hQ.2.2,← hP.2.2,← H.hB.eq] at hh
      exact hh
    exact LinearMap.congr_fun (LinearMap.congr_fun this x) v
  exact ⟨points_fixer u hu H M P Q Y hP hQ hY a1 a2 a3 tab htab h4,a1,a2,a3⟩

end Move

/-! ### Grunddaten -/

/-- Lineare Abbildung mit gegebenen Spalten. -/
noncomputable def line1 (e k : ℕ) (ss : List ℕ) : Vec e →ₗ[F] Vec k :=
  liftCombine fun j => unpack k ss[j.val]!

noncomputable def line2 (d e k : ℕ) (bs : List (List ℕ)) : ActionData d e k :=
  liftCombine fun i => line1 e k bs[i.val]!

theorem line1_ok {ss : List ℕ} (h : ss.length = e) : Table1 (line1 e k ss) ss :=
  ⟨h,fun j => by rw [Interval.unit_single_id]; exact liftCombine_single _ _⟩

theorem line2_ok {bs : List (List ℕ)} (h : bs.length = d)
    (hl : ∀ i : Fin d, (bs[i.val]!).length = e) : Table2 (line2 d e k bs) bs :=
  ⟨h,hl,fun i j => by
    have : line2 d e k bs (unit i) = line1 e k bs[i.val]! := by
      rw [Interval.unit_single_id]; exact liftCombine_single _ _
    rw [this,(line1_ok (hl i)).eq]⟩

def shapeOk (d e : ℕ) (cs : List (List ℕ)) : Bool :=
  Nat.beq cs.length d && cs.all fun c => Nat.beq c.length e

theorem shape_ok {cs : List (List ℕ)} (h : shapeOk d e cs = true) :
    cs.length = d ∧ ∀ i : Fin d, (cs[i.val]!).length = e := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have hl := Nat.beq_eq.mp h1
  refine ⟨hl,fun i => ?_⟩
  have hi := lt_of_lt_of_eq i.isLt hl.symm
  rw [getElem!_pos cs i.val hi]
  exact Nat.beq_eq.mp (List.all_eq_true.mp h2 _ (List.getElem_mem hi))

/-- Die Kreuztafel aus den Zeilen. -/
def crossOk (d m : ℕ) (ps : Places) (rs : List ℕ) (cs : List (List ℕ)) : Bool :=
  (List.range m).all (fun p =>
    Nat.beq (cs[(ps[p]!).1]!)[(ps[p]!).2]! (row rs p)) &&
  (List.range d).all fun i => (List.range i).all fun j => Nat.beq (cs[i]!)[j]! 0

theorem cross_unit_unit (s : Family d e) (i j : Fin d) (a : Fin e) :
    cross s (unit i) (unit j) a = if h : i ≤ j then s.val a ⟨(i,j),h⟩ else 0 := by
  rw [cross,Finset.sum_apply]
  split
  · next h =>
    rw [Finset.sum_eq_single (⟨(i,j),h⟩ : Pair d)]
    · simp [unit,coeff]
    · rintro ⟨⟨x,y⟩,hxy⟩ _ hn
      have : ¬ (i = x ∧ j = y) := fun hh => hn (Subtype.ext (Prod.ext hh.1.symm hh.2.symm))
      by_cases h1 : i = x
      · have h2 : ¬ j = y := fun h2 => this ⟨h1,h2⟩
        simp [unit,h2]
      · simp [unit,h1]
    · simp
  · next h =>
    refine Finset.sum_eq_zero ?_
    rintro ⟨⟨x,y⟩,hxy⟩ _
    by_cases h1 : i = x
    · have h2 : ¬ j = y := fun h2 => h (h1 ▸ h2 ▸ hxy)
      simp [unit,h2]
    · simp [unit,h1]

theorem cross_ok (hp : GoodPlaces d m ps) {s : Family d e} {rs : List ℕ}
    (hr : SolveRows hp s rs) {cs : List (List ℕ)} (hs : shapeOk d d cs = true)
    (hc : crossOk d m ps rs cs = true) : Table2 (crossMap s) cs := by
  obtain ⟨hl,hw⟩ := shape_ok hs
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨hl,hw,fun i j => ?_⟩
  funext a
  rw [crossMap_apply,cross_unit_unit]
  split
  · next h =>
    let q : Pair d := ⟨(i,j),h⟩
    let p := (placesEquiv hp).symm q
    have hg := places_get hp p
    have hq : placesEquiv hp p = q := Equiv.apply_symm_apply _ _
    rw [hq] at hg
    have hh := Nat.beq_eq.mp (List.all_eq_true.mp h1 p.val (List.mem_range.mpr p.isLt))
    rw [hg] at hh
    change (cs[i.val]!)[j.val]! = _ at hh
    rw [hh,row_bit hr.1]
    have := hr.2 a p
    rw [hq] at this
    exact this.symm
  · next h =>
    have hh := Nat.beq_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h2 i.val
      (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr (not_le.mp h)))
    rw [hh,unpack_zero]
    rfl

def compatOk (d e : ℕ) (D : Codes) : Bool :=
  (List.range (2^d)).all fun x => (List.range d).all fun j =>
    let c := bil2 D.cs x (2^j) ^^^ applyBits D.cs[j]! x
    Nat.beq (applyBits D.ss c ^^^ bil2 D.bs x c ^^^ applyBits D.bs[j]! (bil2 D.cs x x)) 0

theorem compat_ok {s : Family d e} {S : Vec e →ₗ[F] Vec k} {B : ActionData d e k} {D : Codes}
    (hc : Table2 (crossMap s) D.cs) (hS : Table1 S D.ss) (hB : Table2 B D.bs)
    (h : compatOk d e D = true) : Compatible s S B := by
  intro x y
  let c1 : Vec d →ₗ[F] Vec e := crossMap s x + (crossMap s).flip x
  let g : Vec d →ₗ[F] Vec k := S.comp c1 + ((B x).comp c1 + B.flip (quad s x))
  have hg : g = 0 := by
    apply lift_hom_ext
    intro j
    rw [← Interval.unit_single_id]
    obtain ⟨w,hw⟩ := (unpack_bijective d).surjective x
    change unpack d w.val = x at hw
    have hh := congrArg (unpack k) (Nat.beq_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp h w.val (List.mem_range.mpr w.isLt)) j.val (List.mem_range.mpr j.isLt)))
    simp only [unpack_xor,hS.apply,hB.apply,(hB.right j).apply,hc.apply,(hc.right j).apply,
      unpack_zero,deltaWords_unpack_pow j,hw,crossMap_apply] at hh
    rw [add_assoc] at hh
    exact hh
  exact LinearMap.congr_fun hg y

theorem full_ok {S : Vec e →ₗ[F] Vec k} {B : ActionData d e k} {ss : List ℕ}
    {bs : List (List ℕ)} (hS : Table1 S ss) (hB : Table2 B bs)
    (h : boundedRank k (ss ++ bs.flatten) = k) : Full S B := by
  rw [full_iff_solve,injective_iff_map_eq_zero]
  intro f hf
  have h1 (v : Vec e) : f (S v) = 0 :=
    congrFun (LinearMap.congr_fun (congrArg Prod.fst hf) v) 0
  have h2 (x : Vec d) (v : Vec e) : f (B x v) = 0 :=
    congrFun (LinearMap.congr_fun (LinearMap.congr_fun (congrArg Prod.snd hf) x) v) 0
  have ht : Submodule.span F (values k (ss ++ bs.flatten)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← boundedRank_eq,h,Interval.finrank_vec_frames]
  have hle : Submodule.span F (values k (ss ++ bs.flatten)) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro v ⟨x,hx,rfl⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
      have := h1 (unit ⟨j,lt_of_lt_of_eq hj hS.len⟩)
      rw [hS.eq,getElem!_pos ss j hj] at this
      exact this
    · obtain ⟨c,hc,hx⟩ := List.mem_flatten.mp hx
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
      have hi' : i < d := lt_of_lt_of_eq hi hB.len
      have hr := hB.row ⟨i,hi'⟩
      change (bs[i]!).length = e at hr
      rw [getElem!_pos bs i hi] at hr
      have := h2 (unit ⟨i,hi'⟩) (unit ⟨j,lt_of_lt_of_eq hj hr⟩)
      rw [hB.eq] at this
      change f (unpack k (bs[i]!)[j]!) = 0 at this
      rw [getElem!_pos bs i hi,getElem!_pos bs[i] j hj] at this
      exact this
  rw [ht] at hle
  exact LinearMap.ext fun v => hle Submodule.mem_top

/-- Gepackte Quadrattafel. -/
def tabAt (e k w x : ℕ) : ℕ × ℕ :=
  ((w >>> ((e+k)*x)) % 2^e,(w >>> ((e+k)*x+e)) % 2^k)

def baseOk (d e k m : ℕ) (ps : Places) (tb : List (List ℕ)) (rs : List ℕ) (D : Codes) (w : ℕ) : Bool :=
  shapeOk d d D.cs && crossOk d m ps rs D.cs && Nat.beq D.ss.length e && shapeOk d e D.bs &&
  compatOk d e D && Nat.beq (boundedRank k (D.ss ++ D.bs.flatten)) k &&
  Nat.beq (solveDim d tb rs) k &&
  (List.range (2^d)).all fun x => same (tabAt e k w x) (D.tabGo d x)

/-- Das universelle Datum eines geprüften Elternteils. -/
theorem base_sound (hp : GoodPlaces d m ps) {s : Family d e} {rs : List ℕ}
    (hr : SolveRows hp s rs) (D : Codes) (w : ℕ)
    (h : baseOk d e k m ps (solveTable d ps) rs D w = true) :
    ∃ T : Universal s k, ∃ t, ∃ u : (standardLayers T.S).Law T.B t, Over u s ∧
      Matches s T.S T.B (fun x => t x x) D ∧ ∀ x < 2^d, tabAt e k w x = D.tabGo d x := by
  simp only [baseOk,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  have c1 := cross_ok hp hr h1 h2
  have c2 : Table1 (line1 e k D.ss) D.ss := line1_ok (Nat.beq_eq.mp h3)
  have c3 : Table2 (line2 d e k D.bs) D.bs := line2_ok (shape_ok h4).1 (shape_ok h4).2
  have hc := compat_ok c1 c2 c3 h5
  let T : Universal s k := ⟨_,_,hc,full_ok c2 c3 (Nat.beq_eq.mp h6),
    (solve_finrank_dim hp hr).trans (Nat.beq_eq.mp h7)⟩
  obtain ⟨t,u,hu,H⟩ := prescribe hc c1 c2 c3
  exact ⟨T,t,u,hu,H,fun x hx => same_eq (List.all_eq_true.mp h8 x (List.mem_range.mpr hx))⟩

#print axioms base_sound
#print axioms moveOk_sound

end Gruppen2048.Binary.Third.Support
