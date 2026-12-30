module

public import Gruppen2048.CubicLineSupport
public import Gruppen2048.CubicLineMove
public import Gruppen2048.CubicLineClass
public import Gruppen2048.CubicLineLaw
public import Gruppen2048.Monomials

/-! Eindeutige Indizierung der Tensoren mit eindimensionalem Träger
durch zwei Linearformen. Bei der zweiten wird der kleinere der
beiden möglichen Bitvektoren gewählt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ} {P : First d}

def covecCode (l : Covec d) : ℕ :=
  pack (fun i : ℕ => if h : i < d then decide (l (unit ⟨i,h⟩) = 1) else false) (List.range d)

theorem covecCode_bit (l : Covec d) (i : Fin d) :
    (covecCode l).testBit i.val = decide (l (unit i) = 1) := by
  rw [covecCode,pack_bit _ (by simp),List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp),Option.getD_some,List.getElem_range,dite_eq_left i.isLt]

theorem covecCode_inj : Function.Injective (covecCode (d := d)) := by
  intro l b he
  have hh (i : Fin d) : l (unit i) = b (unit i) := by
    have h := congrArg (fun z : ℕ => z.testBit i.val) he
    change (covecCode l).testBit _ = (covecCode b).testBit _ at h
    rw [covecCode_bit,covecCode_bit] at h
    rcases scalar_cases (l (unit i)) with hl | hl <;>
      rcases scalar_cases (b (unit i)) with hb | hb <;> simp [hl,hb] at h ⊢
  exact (covec_eq_sum l).trans ((Finset.sum_congr rfl fun i _ =>
    congrArg (fun c : F => c • coordForm i) (hh i)).trans (covec_eq_sum b).symm)

structure LineKey (P : First d) where
  l : Covec d
  b : Covec d
  nz : b ≠ 0
  ne : b ≠ l
  small : covecCode b ≤ covecCode (b+l)
  fixed : pullForm P l = l
  stable : pullForm P b = b ∨ pullForm P b = b+l

namespace LineKey

def tensor (a : LineKey P) := lineTensor a.l a.b

theorem tensor_inj : Function.Injective (tensor (P := P)) := by
  rintro ⟨l,b,hb,hl,h,_,_⟩ ⟨m,c,hc,hm,j,_,_⟩ he
  obtain ⟨rfl,hbc⟩ := (lineTensor_eq l b m c hb hl).mp he
  have heq : b = c := by
    rcases hbc with hbc | hbc
    · exact hbc
    · have hcl : c = b + l := by
        apply LinearMap.ext
        intro x
        rw [hbc,add_assoc]
        have h0 : l+l=0 := LinearMap.ext fun z => tensor_add_self _
        rw [h0,add_zero]
      exact covecCode_inj ((h.trans_eq (congrArg covecCode hcl.symm)).antisymm
        (j.trans_eq (congrArg covecCode hbc.symm)))
  subst c
  rfl

theorem rank (a : LineKey P) : Module.finrank F (tensorRows a.tensor) = 1 :=
  lineTensor_rank _ _ a.nz a.ne

def asKey (he : 0 < e) (a : LineKey P) : Intrinsic.TensorKey P e where
  t := a.tensor
  ht := (lineTensor_fixed _ _ _ a.nz a.ne).mpr ⟨a.fixed,a.stable⟩
  quad := lineTensor_inside _ _
  law := lineTensor_law _ _
  nonzero := by
    intro hz
    have h := tensor_rows_finrank a.tensor (lineTensor_inside _ _)
    rw [a.rank,hz,finrank_bot] at h
    contradiction
  small := a.rank.trans_le he

theorem of_line {l b : Covec d} (hn : tensorSpan (lineTensor l b) ≠ ⊥)
    (ht : tensorMove P (lineTensor l b) = lineTensor l b) :
    ∃ a : LineKey P, a.tensor = lineTensor l b := by
  have nonzero (c : Covec d) (he : lineTensor l c = lineTensor l b) : c ≠ 0 ∧ c ≠ l := by
    have hn' : tensorSpan (lineTensor l c) ≠ ⊥ := he.symm ▸ hn
    have hh : ∃ x, lineTensor l c x ≠ 0 := by
      by_contra! h
      apply hn'
      apply eq_bot_iff.mpr
      rw [tensorSpan,Submodule.span_le]
      rintro _ ⟨x,rfl⟩
      rw [h]
      exact Submodule.zero_mem _
    obtain ⟨x,hx⟩ := hh
    constructor
    · rintro rfl
      simp [lineTensor] at hx
    · rintro rfl
      rcases scalar_cases (c x) with h | h <;> simp [lineTensor,h,tensor_add_self] at hx
  obtain ⟨hb,hl⟩ := nonzero b rfl
  have mk (c : Covec d) (he : lineTensor l c = lineTensor l b)
      (hs : covecCode c ≤ covecCode (c+l)) :
      ∃ a : LineKey P, a.tensor = lineTensor l b := by
    obtain ⟨h0,h1⟩ := nonzero c he
    have hm := (lineTensor_fixed P l c h0 h1).mp (by rw [he,ht])
    exact ⟨⟨l,c,h0,h1,hs,hm.1,hm.2⟩,he⟩
  rcases le_total (covecCode b) (covecCode (b+l)) with h | h
  · exact mk b rfl h
  · have h0 : l+l=0 := LinearMap.ext fun z => tensor_add_self _
    apply mk (b+l)
    · symm
      exact (lineTensor_eq l b l (b+l) hb hl).mpr ⟨rfl,Or.inr (by rw [add_assoc,h0,add_zero])⟩
    · rwa [add_assoc,h0,add_zero]

theorem complete (u : Intrinsic.TensorKey P e) (h : Module.finrank F (tensorRows u.t) = 1) :
    ∃ a : LineKey P, a.tensor = u.t := by
  have hs := (tensor_rows_finrank _ u.quad).symm.trans h
  obtain ⟨l,hl⟩ := tensor_line_leg u.t u.law hs
  obtain ⟨b,hb⟩ := tensorLaw_line l u.t u.law u.quad hl
  rw [hb]
  exact of_line (hb ▸ u.nonzero) (by rw [← hb,u.ht])

end LineKey

end Gruppen2048.Binary.Third
