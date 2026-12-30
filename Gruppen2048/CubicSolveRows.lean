module

public import Gruppen2048.CubicSolveRank
public import Gruppen2048.CubicSolveGroup
public import Gruppen2048.CubicBlockBits
public import Gruppen2048.CubicCoeffBits

/-! Die Rechnung für einen Zeilenraum E, der durch gepackte Wörter gegeben
ist. Die Wahl der Basis von E und der Familie spielt keine Rolle. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {d e m h : ℕ} {ps : Places}

/-- Unabhängige Zeilen der richtigen Anzahl und Breite. -/
abbrev GoodRows (e m : ℕ) (rs : List ℕ) : Prop :=
  rs.length = e ∧ (∀ x ∈ rs, x < 2^m) ∧ bitRank rs = e

theorem rows_values {rs : List ℕ} (hl : rs.length = e) (n : ℕ) :
    {v | v ∈ rs.map (unpack n)} = Set.range fun k : Fin e => unpack n rs[k.val]! := by
  ext v
  change v ∈ rs.map (unpack n) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    refine ⟨⟨i,hl ▸ hi⟩,?_⟩
    change unpack n rs[i]! = _
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    rfl
  · rintro ⟨k,rfl⟩
    have hi : k.val < rs.length := hl.symm ▸ k.isLt
    refine ⟨rs[k.val]!,?_,rfl⟩
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi

/-- Zu gepackten unabhängigen Zeilen gehört eine Familie. -/
theorem rows_exists (hp : GoodPlaces d m ps) {rs : List ℕ} (hr : GoodRows e m rs) :
    ∃ s : Family d e, SolveRows hp s rs := by
  have hi : LinearIndependent F (fun k : Fin e => unpack m rs[k.val]!) := by
    rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin,Set.finrank,
      ← rows_values hr.1,← bitRank_eq m rs hr.2.1]
    exact hr.2.2.symm
  let f := LinearEquiv.funCongrLeft F F (placesEquiv hp).symm
  refine ⟨⟨fun k => f (unpack m rs[k.val]!),hi.map' f.toLinearMap f.ker⟩,hr.1,?_⟩
  intro k p
  change _ = unpack m rs[k.val]! ((placesEquiv hp).symm (placesEquiv hp p))
  rw [Equiv.symm_apply_apply]

/-- Der Zeilenraum der Familie wird von den gepackten Zeilen erzeugt. -/
theorem rows_middle (hp : GoodPlaces d m ps) {s : Family d e} {rs : List ℕ}
    (hr : SolveRows hp s rs) :
    middleSpace s = Submodule.span F (vectors (coeffCodec hp) rs) := by
  have hrow (k : Fin e) :
      coeffCodec hp (middleMap s (middleMatchRow k)) = unpack m rs[k.val]! := by
    funext p
    rw [hr.2 k p]
    rfl
  apply le_antisymm
  · rintro _ ⟨U,rfl⟩
    have hU : U = ∑ k, U (unit k) 0 • middleMatchRow k := by
      refine LinearMap.ext fun w => funext fun i => ?_
      rw [Subsingleton.elim i 0]
      conv_lhs => rw [← vec_units w,map_sum]
      rw [Finset.sum_apply,LinearMap.sum_apply,Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
      rfl
    rw [hU,map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨rs[k.val]!,?_,hrow k⟩)
    have hi : k.val < rs.length := hr.1.symm ▸ k.isLt
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  · rw [Submodule.span_le]
    rintro v ⟨x,hx,hv⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    refine ⟨middleMatchRow ⟨i,hr.1 ▸ hi⟩,(coeffCodec hp).injective ?_⟩
    rw [hrow,hv]
    change unpack m rs[i]! = _
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    rfl

/-- Die Dimension für jede Familie mit dem gegebenen Zeilenraum. -/
theorem solve_finrank_rows (hp : GoodPlaces d m ps) {rs : List ℕ} (hr : GoodRows e m rs)
    {s : Family d e} (hs : middleSpace s = Submodule.span F (vectors (coeffCodec hp) rs)) :
    Module.finrank F (solveSpace s) = solveDim d (solveTable d ps) rs := by
  obtain ⟨t,ht⟩ := rows_exists hp hr
  rw [solve_finrank_same (hs.trans (rows_middle hp ht).symm),solve_finrank_dim hp ht]

/-- Dasselbe bis auf einen Basiswechsel der ersten Schicht. -/
theorem solve_finrank_moved (hp : GoodPlaces d m ps) {rs : List ℕ} (hr : GoodRows e m rs)
    {s : Family d e} (P : Vec d ≃ₗ[F] Vec d)
    (hs : (middleSpace s).map (changeCoeffs P 1) =
      Submodule.span F (vectors (coeffCodec hp) rs)) :
    Module.finrank F (solveSpace s) = solveDim d (solveTable d ps) rs := by
  obtain ⟨t,ht⟩ := rows_exists hp hr
  rw [solve_finrank_middle P (hs.trans (rows_middle hp ht).symm),solve_finrank_dim hp ht]

/-- Reicht die berechnete Dimension nicht, so gibt es keine Nachkommen. -/
theorem no_descendant_rows (hp : GoodPlaces d m ps) {rs : List ℕ} {s : Family d e}
    (hr : SolveRows hp s rs) (hd : solveDim d (solveTable d ps) rs < h)
    {G : Type} [Group G] [Finite G] (hg : PC.HasShape G [d,e,h]) :
    IsEmpty ((G ⧸ series G 2) ≃* Twist s) :=
  no_descendant (MulEquiv.refl _) ((solve_finrank_dim hp hr).trans_lt hd) hg

end Gruppen2048.Binary.Third.Pairing
