module

public import Gruppen2048.LayerRootRowGenerators
public import Gruppen2048.Span

/-! Squares of lifts generate the entire first factor. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

theorem fromTwistBase {d e : ℕ} {s : Family d e} (p : Twist s → Prop) (h0 : p 1)
    (hm : ∀ x y, p x → p y → p (x*y))
    (hr : ∀ i, p (0,unit i)) (x : Twist s) : p x := by
  refine fromTwistUnits p h0 hm ?_ hr x
  intro i
  have lift (v : Vec d) : ∃ w, p (w,v) := by
    refine fromVectorUnits (fun z => ∃ w, p (w,z)) ⟨0,h0⟩ ?_ (fun j => ⟨0,hr j⟩) v
    rintro a b ⟨w,hw⟩ ⟨z,hz⟩
    exact ⟨_,hm (w,a) (z,b) hw hz⟩
  have all (w : Vec e) (hw : w ∈ AddSubgroup.closure (Set.range (quad s))) : p (w,0) := by
    induction hw using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨v,rfl⟩ := ha
      obtain ⟨z,hz⟩ := lift v
      have hpow (g : Twist s) (hg : p g) : p (g ^ 2) := by
        rw [pow_two]
        exact hm g g hg hg
      exact (congrArg p (twist_square s (z,v))).mp (hpow _ hz)
    | zero => exact h0
    | add a b _ _ ha hb =>
      have hh := hm (a,0) (b,0) ha hb
      change p (a+b+cross s 0 0,(0 : Vec d)+0) at hh
      simpa [cross] using hh
    | neg a _ ha => rwa [neg_eq_of_add_eq_zero_left (twice a)]
  exact all (unit i) (by rw [quad_span]; exact AddSubgroup.mem_top _)

#print axioms fromTwistBase

end Gruppen2048.Binary.Fourth.Layer
