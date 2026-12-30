module

public import Gruppen2048.CubicSupportWords
public import Gruppen2048.CubicCoeffWords
public import Gruppen2048.CubicCommuteCheck
public import Gruppen2048.CubicTensorFiber
public import Gruppen2048.CubicTensorSymmetry

/-! Jeder Eintrag wird durch die Matrixrechnung ausgewertet. Unter
gleichzeitigen Basiswechseln, die den ersten Operator festlassen, bleibt
der Eintrag unverändert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {d m k e : ℕ} {P Q : First d} {ps : Places} {gs ys zs : List ℕ}

theorem lineTotal_eq (hp : GoodPlaces d m ps) (hg : DualColumns P gs)
    (a : LineKey P) (he : 0 < e) (hk : k ≤ 5) :
    lineTotal d m k ps gs (covecCode a.l) (covecCode a.b) =
      (a.asKey he).cumulative k := by
  let fs := coeffWords ps gs
  have hf := coeffWords_ok hp hg
  have hr : tensorRows a.tensor = Submodule.span F
      (vectors (coeffCodec hp) [lineWord ps (covecCode a.l) (covecCode a.b)]) := by
    rw [lineWord_singleton hp]
    exact lineTensor_rows a.l a.b
  have hs : restrictions P a.tensor = Submodule.span F (vectors (coeffCodec hp)
      (deltaWords m fs ++ supportWords d ps (covecCode a.l))) := by
    rw [vectors_append,Submodule.span_union,supportWords_span hp,deltaWords_span hf]
    exact line_restrictions P a.l a.b a.nz a.ne
  refine evalTotal_eq (coeffCodec hp) (changeCoeffs P 1) hf ?_ ?_ _ _
    hr hs ((a.asKey he).pair 0).lower (restrictions_le P a.tensor) hk
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact lineWord_bound hp _ _
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact deltaWords_bound hf x h
    · exact supportWords_bound hp _ x h

theorem lineCell_eq (hp : GoodPlaces d m ps) (hg : DualColumns P gs)
    (a : LineKey P) (hk : k ≤ 4) :
    lineCell d m k ps gs (covecCode a.l) (covecCode a.b) =
      (a.asKey (e := k+2) (by omega)).value := by
  have he : 0 < k+2 := by omega
  rw [lineCell,lineTotal_eq hp hg a he (by omega),lineTotal_eq hp hg a he (by omega)]
  exact (a.value_diff hk).symm

theorem lineCell_motion (hp : GoodPlaces d m ps) (hg : DualColumns P gs)
    (hk : k ≤ 4) (a b : LineKey P)
    (h : P * Q = Q * P) (hQ : DualColumns Q zs)
    (hl : applyBits zs (covecCode a.l) = covecCode b.l)
    (hb : applyBits zs (covecCode a.b) = covecCode b.b ∨
      applyBits zs (covecCode a.b) = covecCode b.b ^^^ covecCode b.l) :
    lineCell d m k ps gs (covecCode a.l) (covecCode a.b) =
    lineCell d m k ps gs (covecCode b.l) (covecCode b.b) := by
  obtain ⟨hl',hb'⟩ := moveCodes_ok hQ a b hl hb
  rw [lineCell_eq hp hg a hk,lineCell_eq hp hg b hk,
    Intrinsic.TensorKey.value_fiber _ (by omega),Intrinsic.TensorKey.value_fiber _ (by omega)]
  exact Intrinsic.fiber_codes h a b hl' hb' _

end Gruppen2048.Binary.Third.Pairing
