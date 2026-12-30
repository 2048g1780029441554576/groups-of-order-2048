module

public import Gruppen2048.CubicSmallShift

/-! A class acting trivially on the universal last layer descends with
trivial last-layer action in every basis of every quotient. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Shift

open Pairing Wide Wide.Three Support Packed

variable {d n e h m t : ℕ} {ps : Places} {s : Family d e} {D : Codes}
    {tab : ℕ → ℕ × ℕ} {P : First d}

theorem factor (T : Universal s t) (u : SolvePairs s h) :
    ∃ p : Vec t →ₗ[F] Vec h, (∀ v, (ofPair u).S v = p (T.S v)) ∧
      ∀ x v, (ofPair u).B x v = p (T.B x v) := by
  obtain ⟨E,hE⟩ := T.equiv_exists
  have he (j : Fin h) : ∃ f : Module.Dual F (Vec t),
      solveMap u.property.1 (coordForm j) = solveMap T.ok f := by
    obtain ⟨v,hv⟩ := E.surjective (solveMap u.property.1 (coordForm j))
    exact ⟨_,hv.symm.trans (hE v)⟩
  choose f hf using he
  refine ⟨LinearMap.pi f,fun v => ?_,fun x v => ?_⟩
  · funext j
    exact congrArg (fun z : solveSpace s => z.val.1 v 0) (hf j)
  · funext j
    exact congrArg (fun z : solveSpace s => z.val.2 x v 0) (hf j)

variable (M : Setup s t D tab) (hg : M.Good P 1)
    (π : Coeffs d →ₗ[F] Vec m) (hs : Function.Surjective π) (hπ : LinearMap.ker π = space P s)

include hg hs hπ in
theorem score_eq (u : SolvePairs s h) :
    score (ofPair u) P = 2^(h*m - Module.finrank F (Submodule.span F
      (Set.range fun p : Fin d × Fin e => project π h (shear (ofPair u) p.1 p.2)))) := by
  obtain ⟨p,hS,hB⟩ := factor M.T u
  obtain ⟨hfix,Q,hq,ha,hb⟩ := hg
  have hu : (ofPair u).Admits (ofPair u) (P,Q,1) := by
    refine ⟨hq,fun v => ?_,fun x v => ?_⟩
    · change (ofPair u).S v = (ofPair u).S (Q v)
      rw [hS,hS,← ha]
      rfl
    · change (ofPair u).B x v = (ofPair u).B (P x) (Q v)
      rw [hB,hB,← hb]
      rfl
  let g : (ofPair u).stabilizer := ⟨(P,Q,1),hu⟩
  exact fixed (ofPair u) π hπ hs g rfl rfl
    (fixed_of_fixer (p := p) (ofPair u) (s := s) rfl M.T.full hS hB M.u M.over g hfix)

variable (C : Vec t ≃ₗ[F] solveSpace s) (ys : Fin d → Fin e → Fin t → ℕ)

include hg hs hπ in
theorem value (hys : Shears C π ys) (R : Echelon h t) :
    Wide.score (ofPair (R.based C)) P =
      linearValue (m*h) ((columns ys).map (mix (R.maskList m))) := by
  let A := ofPair (R.based C)
  have he : values (h*m) ((columns ys).map (mix (R.maskList m))) =
      Set.range fun p : Fin d × Fin e => project π h (shear A p.1 p.2) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
      obtain ⟨i,k,rfl⟩ := (column_mem ys).mp hu
      exact ⟨(i,k),hys.value _ _ _ _ _ _⟩
    · rintro ⟨⟨i,k⟩,rfl⟩
      exact ⟨_,List.mem_map.mpr ⟨_,(column_mem ys).mpr ⟨i,k,rfl⟩,rfl⟩,
        (hys.value _ _ _ _ _ _).symm⟩
  rw [score_eq M hg π hs hπ,linearValue,mul_comm m h,boundedRank_eq,he]

#print axioms factor
#print axioms value

end Gruppen2048.Binary.Third.Small.Shift
