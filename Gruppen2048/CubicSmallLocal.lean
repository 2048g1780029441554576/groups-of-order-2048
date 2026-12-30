module

public import Gruppen2048.CubicSmallVerified

/-! A fixed point on each stable quotient suffices even when the universal
extension has no fixed point. Only the graded action is needed to discard
the other quotients. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Local

open Pairing Wide Wide.Three Support Charts

variable {d n e t h : ℕ} {s : Family d e} {ps : Places} {rs gs : List ℕ}
    {D : Codes} {tab : ℕ → ℕ × ℕ} {P : First d} {Q : First e} {Y : First t}
    {p : Chart} {R : Ticket}

def graded (d e : ℕ) (ps : Places) (rs : List ℕ) (D : Codes) (a : Move) :=
  quadOk e (coeffWords ps (transpose d a.pc)) rs rs a.qc &&
  (List.range e).all (fun j => Nat.beq (applyBits a.yc D.ss[j]!) (applyBits D.ss a.qc[j]!)) &&
  (List.range d).all (fun l => (List.range e).all fun j =>
    Nat.beq (applyBits a.yc (D.bs[l]!)[j]!) (bil2 D.bs a.pc[l]! a.qc[j]!))

theorem acts (hp : GoodPlaces d n ps) (hr : SolveRows hp s rs)
    (M : Setup s t D tab) {a : Move}
    (hP : Encodes P a.pc) (hQ : Encodes Q a.qc) (hY : Encodes Y a.yc)
    (hok : graded d e ps rs D a = true) : Acts s M.T.S M.T.B P Q Y := by
  simp only [graded,Bool.and_eq_true] at hok
  obtain ⟨⟨h1,h2⟩,h3⟩ := hok
  refine ⟨quad_ok hp hr hr hP hQ h1,?_,?_⟩
  · have he : Y.toLinearMap.comp M.T.S = M.T.S.comp Q.toLinearMap := by
      apply lift_hom_ext
      intro j
      rw [← Interval.unit_single_id]
      have hh := congrArg (unpack t) (Nat.beq_eq.mp
        (List.all_eq_true.mp h2 j.val (List.mem_range.mpr j.isLt)))
      rw [hY.apply,M.mat.hS.apply,← hQ.2.2,← M.mat.hS.eq] at hh
      exact hh
    exact fun v => LinearMap.congr_fun he v
  · have he : M.T.B.compr₂ Y.toLinearMap = M.T.B.compl₁₂ P.toLinearMap Q.toLinearMap := by
      apply lift_hom_ext
      intro l
      apply lift_hom_ext
      intro j
      rw [← Interval.unit_single_id,← Interval.unit_single_id]
      have hh := congrArg (unpack t) (Nat.beq_eq.mp (List.all_eq_true.mp
        (List.all_eq_true.mp h3 l.val (List.mem_range.mpr l.isLt)) j.val
          (List.mem_range.mpr j.isLt)))
      rw [hY.apply,M.mat.hB.apply,← hQ.2.2,← hP.2.2,← M.mat.hB.eq] at hh
      exact hh
    exact fun x v => LinearMap.congr_fun (LinearMap.congr_fun he x) v

structure Lift where
  dl : List ℕ
  el : List (List ℕ)
  ls : List ℕ
  fs : List ℕ

def projected (D : Codes) (p : Chart) (w : Lift) : Codes :=
  ⟨D.cs,comp p.cols D.ss,D.bs.map (comp p.cols),w.dl,w.el⟩

def restrict (a : Move) (p : Chart) (w : Lift) : Move :=
  ⟨a.pc,a.qc,p.candidate a.yc,w.ls,w.fs⟩

def good (d e h : ℕ) (ps : Places) (rs : List ℕ) (R : Ticket) (p : Chart) (w : Lift) :=
  let D := projected R.codes p w
  moveOk D d e h rs (D.tabGo d) (coeffWords ps (transpose d R.move.pc)) (restrict R.move p w)

theorem local_score (hp : GoodPlaces d n ps) (hr : SolveRows hp s rs)
    (M : Setup s t R.codes tab) (hu : p.Good t h)
    (hP : Encodes P R.move.pc) (hQ : Encodes Q R.move.qc) (hY : Encodes Y R.move.yc)
    (hd : DualColumns P gs) (hs : p.stable R.move.yc = true)
    (w : Lift) (hw : good d e h ps rs R p w = true) :
    score (Chart.model M.T hu) P = linearValue (h*n)
      (differences h n ps gs (p.candidate R.move.yc) ++
        Chart.motion d e h n ps rs R.codes p) := by
  let A := Chart.model M.T hu
  let C := projected R.codes p w
  obtain ⟨Z,hZ,_⟩ := Chart.descends hu hY hs
  have hm := Chart.motion_ok M hu
  have h1 : Table1 A.S C.ss := ⟨by
    simp only [C,projected,comp,List.length_map,M.mat.hS.len],hm.1⟩
  have h2 : Table2 A.B C.bs := by
    refine ⟨by simp only [C,projected,List.length_map,M.mat.hB.len],?_,hm.2⟩
    intro l
    simp only [C,projected,map_bang _ (lt_of_lt_of_eq l.isLt M.mat.hB.len.symm),
      comp,List.length_map,M.mat.hB.row]
  obtain ⟨_,u,ho,H⟩ := prescribe (D := C) A.ok (s := s) M.mat.cross h1 h2
  obtain ⟨hf,ha⟩ := moveOk_sound hp hr u ho H (C.tabGo d) (fun _ _ => rfl)
    (restrict R.move p w) hP hQ hZ hw
  have hA : A.Admits A (P,Q,Z) := ⟨ha.1,ha.2.1,ha.2.2⟩
  let g : A.stabilizer := ⟨(P,Q,Z),hA⟩
  have hx := fixed_of_fixer (p := LinearMap.id) A (s := s) rfl A.full
    (fun _ => rfl) (fun _ _ => rfl) u ho g hf
  exact (score_eq _ g).trans (term_words_fixed g hp hr hm hd hZ hx)

#print axioms acts
#print axioms local_score

end Gruppen2048.Binary.Third.Small.Local
