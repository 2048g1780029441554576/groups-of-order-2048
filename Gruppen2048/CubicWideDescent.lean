module

public import Gruppen2048.CubicWideCharts
public import Gruppen2048.CubicSupportEval

/-! A change of basis descends to a chart precisely when the candidate
computed using its right inverse intertwines the two maps. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Charts

open Pairing Support

variable {d e k h m : ℕ} {s : Family d e} {p : Chart} {D : Codes}
  {tab : ℕ → ℕ × ℕ} {P : First d} {Y : First k} {ys : List ℕ}

theorem inv_good (M : Setup s k D tab) (hg : M.Good P Y) : M.Good P⁻¹ Y⁻¹ := by
  obtain ⟨hp,Q,hq,hs,hb⟩ := hg
  have he (x : Vec d) : P (P⁻¹ x) = x := P.apply_symm_apply x
  refine ⟨Subgroup.inv_mem _ hp,Q⁻¹,fun x => ?_,fun v => ?_,fun x v => ?_⟩
  · apply Q.injective
    change Q (Q.symm _) = _
    rw [Q.apply_symm_apply,hq,he]
  · apply Y.injective
    change Y (Y.symm _) = Y (M.T.S (Q.symm v))
    rw [Y.apply_symm_apply,hs,Q.apply_symm_apply]
  · apply Y.injective
    change Y (Y.symm _) = Y (M.T.B _ (Q.symm v))
    rw [Y.apply_symm_apply,hb,Q.apply_symm_apply,he]

namespace Chart

def candidate (p : Chart) (ys : List ℕ) : List ℕ := comp (comp p.cols ys) p.back

def stable (p : Chart) (ys : List ℕ) : Bool :=
  comp (p.candidate ys) p.cols == comp p.cols ys

theorem candidate_eq (hp : p.Good k h) (hy : Encodes Y ys) (j : Fin h) :
    unpack h (p.candidate ys)[j.val]! = p.proj k h (Y (unpack k p.back[j.val]!)) := by
  have ht : Table1 ((p.proj k h).comp Y.toLinearMap) (comp p.cols ys) := by
    refine ⟨by rw [comp,List.length_map,hy.1],fun i => ?_⟩
    rw [comp,map_bang _ (lt_of_lt_of_eq i.isLt hy.1.symm),hp.table.apply,← hy.2.2]
    rfl
  rw [candidate,comp,map_bang _ (lt_of_lt_of_eq j.isLt hp.inv.symm),ht.apply]
  rfl

theorem candidate_small (hp : p.Good k h) : ∀ x ∈ p.candidate ys, x < 2^h := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  refine applyBits_lt ?_ y
  intro z hz
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
  exact applyBits_lt hp.small v

theorem descends (hp : p.Good k h) (hy : Encodes Y ys)
    (hs : p.stable ys = true) : ∃ Z : First h, Encodes Z (p.candidate ys) ∧
      ∀ v, Z (p.proj k h v) = p.proj k h (Y v) := by
  let Z0 := line1 h h (p.candidate ys)
  have hz : Table1 Z0 (p.candidate ys) := line1_ok (by rw [candidate,comp,List.length_map,hp.inv])
  have he : Z0.comp (p.proj k h) = (p.proj k h).comp Y.toLinearMap := by
    apply lift_hom_ext
    intro i
    rw [← Interval.unit_single_id]
    have eq := congrArg (fun l : List ℕ => unpack h l[i.val]!) (eq_of_beq hs)
    dsimp only [comp] at eq
    rw [map_bang _ (lt_of_lt_of_eq i.isLt hp.table.len.symm),
      map_bang _ (lt_of_lt_of_eq i.isLt hy.1.symm),hz.apply,hp.table.apply,
      ← hp.table.eq,← hy.2.2] at eq
    exact eq
  have ho : Function.Surjective Z0 := by
    intro w
    obtain ⟨v,rfl⟩ := hp.onto w
    obtain ⟨v',rfl⟩ := Y.surjective v
    exact ⟨_,LinearMap.congr_fun he v'⟩
  exact ⟨LinearEquiv.ofBijective Z0 ⟨Finite.injective_iff_surjective.mpr ho,ho⟩,
    ⟨hz.len,candidate_small hp,hz.eq⟩,fun v => LinearMap.congr_fun he v⟩

theorem stable_of_intertwines (hp : p.Good k h) (hy : Encodes Y ys)
    (Z : First h) (hz : ∀ v, Z (p.proj k h v) = p.proj k h (Y v)) : p.stable ys = true := by
  have hZ : Encodes Z (p.candidate ys) := by
    refine ⟨by rw [candidate,comp,List.length_map,hp.inv],candidate_small hp,fun j => ?_⟩
    rw [candidate_eq hp hy,← hz,hp.right]
  apply beq_iff_eq.mpr
  apply List.ext_getElem
  · rw [comp,comp,List.length_map,List.length_map,hp.table.len,hy.1]
  · intro i hi hj
    have hl : i < k := by simpa only [comp,List.length_map,hy.1] using hj
    let j : Fin k := ⟨i,hl⟩
    rw [← getElem!_pos _ i hi,← getElem!_pos _ i hj]
    change (comp _ _)[j.val]! = (comp _ _)[j.val]!
    rw [comp,comp,map_bang _ (lt_of_lt_of_eq j.isLt hp.table.len.symm),
      map_bang _ (lt_of_lt_of_eq j.isLt hy.1.symm)]
    apply unpack_inj (k := h) (applyBits_lt hZ.2.1 _) (applyBits_lt hp.small _)
    rw [hZ.apply,hp.table.apply,← hp.table.eq,← hy.2.2,hz]

def motion (d e h m : ℕ) (ps : Places) (rs : List ℕ) (D : Codes) (p : Chart) : List ℕ :=
  motions d e h m ps rs (comp p.cols D.ss) (D.bs.map (comp p.cols))

theorem motion_ok (M : Setup s k D tab) (hp : p.Good k h) :
    SolutionColumns (model M.T hp) (comp p.cols D.ss) (D.bs.map (comp p.cols)) := by
  constructor
  · intro j
    rw [comp,map_bang _ (lt_of_lt_of_eq j.isLt M.mat.hS.len.symm),hp.table.apply,← M.mat.hS.eq]
    rfl
  · intro l j
    rw [map_bang _ (lt_of_lt_of_eq l.isLt M.mat.hB.len.symm),comp,
      map_bang _ (lt_of_lt_of_eq j.isLt (M.mat.hB.row l).symm),hp.table.apply,← M.mat.hB.eq]
    rfl

theorem score_eq_value (M : Setup s k D tab) (hp : p.Good k h)
    {ps : Places} {rs gs : List ℕ} (hg : GoodPlaces d m ps) (hr : SolveRows hg s rs)
    (hP : M.Good P Y) (hd : DualColumns P gs) (hy : Encodes Y ys) :
    score (model M.T hp) P =
      if p.stable ys then linearValue (h*m)
        (differences h m ps gs (p.candidate ys) ++ motion d e h m ps rs D p) else 0 := by
  obtain ⟨hfix,Q,hq,hS,hB⟩ := hP
  split
  · next hok =>
    obtain ⟨Z,hZ,hz⟩ := descends hp hy hok
    have ha : (model M.T hp).Admits (model M.T hp) (P,Q,Z) := by
      refine ⟨hq,fun v => ?_,fun x v => ?_⟩
      · change Z (p.proj k h (M.T.S v)) = p.proj k h (M.T.S (Q v))
        rw [hz,hS]
      · change Z (p.proj k h (M.T.B x v)) = p.proj k h (M.T.B (P x) (Q v))
        rw [hz,hB]
    let g : (model M.T hp).stabilizer := ⟨(P,Q,Z),ha⟩
    have hf := fixed_of_fixer (p := p.proj k h) (model M.T hp) (s := s) rfl M.T.full
      (fun _ => rfl) (fun _ _ => rfl) M.u M.over g hfix
    exact (score_eq _ g).trans (term_words_fixed g hg hr (motion_ok M hp) hd hZ hf)
  · next hn =>
    refine score_zero _ _ ?_
    rintro ⟨⟨⟨R,Q',Z⟩,ha⟩,he⟩
    change (model M.T hp).Admits (model M.T hp) (R,Q',Z) at ha
    change R = P at he
    subst R
    have hQ := middle_match_unique s s P Q Q' hq ha.quad_eq
    subst Q'
    have hz : Z.toLinearMap.comp (p.proj k h) = (p.proj k h).comp Y.toLinearMap := by
      apply solve_values_ext M.T.full
      · intro v
        change Z (p.proj k h (M.T.S v)) = p.proj k h (Y (M.T.S v))
        rw [hS]
        exact ha.square_eq v
      · intro x v
        change Z (p.proj k h (M.T.B x v)) = p.proj k h (Y (M.T.B x v))
        rw [hB]
        exact ha.action_eq x v
    exact hn (stable_of_intertwines hp hy Z (fun v => LinearMap.congr_fun hz v))

#print axioms score_eq_value

end Chart

end Gruppen2048.Binary.Third.Wide.Charts
