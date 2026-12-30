module

public import Gruppen2048.CubicWideSupportDiff

/-! Full support is equivalent to trivial common kernel of the square
map and the action matrices. It suffices to test the coordinate vectors
in the first layer. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d r h : ℕ} (A : Datum d r h)

def Minimal : Prop := (forget A).rows = (forget A).E

theorem minimal_move (a : Base d r h) (g : Changes d h) :
    (g • a).rows = (g • a).E ↔ a.rows = a.E := by
  constructor
  · intro hh
    have hu := (g • a).rows_move g⁻¹
    rw [inv_smul_smul,hh] at hu
    exact hu.trans (congrArg Base.E (inv_smul_smul g a))
  · intro hh
    rw [Base.rows_move,hh]
    rfl

theorem Minimal.of_kernel (hk : ∀ w, A.S w = 0 → (∀ x, A.B x w = 0) → w = 0) :
    Minimal A := by
  let a := forget A
  let c : Root d (Module.finrank F a.rows) h := rootOf ⟨a,rfl⟩
  have he : forget c.val.rep = c.val := Base.forget_rep _
  obtain ⟨R⟩ := Restriction.exists_of (A := c.val.rep) (D := A)
    (by rw [he]; rfl) (by
      change (forget c.val.rep).E ≤ a.E
      rw [he]
      exact a.rows_le)
  have hi : Function.Injective R.L := (injective_iff_map_eq_zero _).mpr fun w hw =>
    hk w (by rw [R.square_eq,hw,map_zero]) (fun x => by rw [R.action_eq,hw,map_zero])
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  rw [Interval.finrank_vec_frames,Interval.finrank_vec_frames] at hr
  exact Submodule.eq_of_le_of_finrank_le a.rows_le (a.dim.le.trans hr)

theorem Minimal.kernel (ha : Minimal A) (w : Vec r) (hs : A.S w = 0)
    (hb : ∀ x, A.B x w = 0) : w = 0 := by
  let K := LinearMap.ker (LinearMap.applyₗ (R := F) (M := Vec r) (M₂ := Vec 1) w)
  have hh : (forget A).rows ≤ K.map (middleMap A.s) := by
    refine iSup_le fun f => ?_
    let p := solvePair A.S A.B f
    let L := supportMap p.1 p.2
    have hz : L w = 0 := by
      refine Prod.ext (LinearMap.ext fun x => ?_) ?_
      · change f (A.B x w) = 0
        rw [hb,map_zero]
      · change f (A.S w) = 0
        rw [hs,map_zero]
    rintro a ⟨U,hU⟩
    refine ⟨U.comp L,?_,diag_injective (funext fun x => ?_)⟩
    · change U (L w) = 0
      rw [hz,map_zero]
    · rw [middle_diag,hU]
      rfl
  change (forget A).rows = middleSpace A.s at ha
  rw [ha] at hh
  funext i
  obtain ⟨V,hV,he⟩ := hh (LinearMap.mem_range_self _ (middleMatchRow i))
  have heq := middle_injective _ he
  subst V
  exact congrFun (show middleMatchRow i w = 0 from hV) 0

theorem minimal_iff :
    Minimal A ↔ ∀ w, A.S w = 0 → (∀ i : Fin d, A.B (unit i) w = 0) → w = 0 := by
  refine ⟨fun ha w hs hb => Minimal.kernel A ha w hs fun x => ?_,
    fun h => Minimal.of_kernel A fun w hs hb => h w hs fun i => hb (unit i)⟩
  rw [← vec_units x,map_sum,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul,LinearMap.smul_apply,hb,smul_zero]

#print axioms minimal_iff

end Gruppen2048.Binary.Third.Wide
