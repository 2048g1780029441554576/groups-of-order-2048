module

public import Gruppen2048.CubicSmallSegment

/-! Sums indexed just by the row lists, for concatenating certificate blocks. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Pairing Wide Packed

variable {d n t h : ℕ} {ps : Places}

noncomputable def contribution (hp : GoodPlaces d n ps) (e h : ℕ) (r : List ℕ) : ℕ :=
  if g : GoodRows e n r then parentTotal (family hp g) h else 0

def entries (rs : List (Sample n t)) := rs.map fun r => r.data.rows

def Result (hp : GoodPlaces d n ps) (e h : ℕ) (rs : List (List ℕ)) (k : ℕ) : Prop :=
  (∀ r ∈ rs, GoodRows e n r) ∧ (rs.map (contribution hp e h)).sum = k

namespace Result

variable {hp : GoodPlaces d n ps} {e m w k j : ℕ}

theorem append {a b : List (List ℕ)} (ha : Result hp e h a k) (hb : Result hp e h b j) :
    Result hp e h (a ++ b) (k+j) := by
  refine ⟨?_, by rw [List.map_append, List.sum_append, ha.2, hb.2]⟩
  intro r hr
  exact (List.mem_append.mp hr).elim (ha.1 r) (hb.1 r)

theorem prove (hp : GoodPlaces d n ps) (hd : d ≤ 6) (L : List (Shape h t))
    (hn : (L.map Shape.p).Nodup) (hh : h ≤ t)
    (hc : size (L.map Shape.chart) = frames t h / frames h h)
    (hm : m*h ≤ w) (hl : d*e ≤ w)
    (hb : size (L.map Shape.chart) * 2^(d*e) < base w - 1)
    (rs : List (Sample n t))
    (hr : rs.all (Sample.check d e m ps (Witness.tables d ps)) = true)
    (hk : Sample.sum d e m w ps L rs = k) :
    Result hp e h (entries rs) k := by
  have hw (r : Sample n t) (h : r ∈ rs) := Bool.and_eq_true_iff.mp
    (show decide (r.data.Valid d e m ps) && _ = true from List.all_eq_true.mp hr r h)
  have hv (r : Sample n t) (h : r ∈ rs) := of_decide_eq_true (hw r h).1
  constructor
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact (hv a ha).1
  · rw [← hk, entries, List.map_map, Sample.sum]
    refine congrArg List.sum (List.map_congr_left fun r h => ?_)
    rw [Function.comp_apply, contribution, dite_eq_left (hv r h).1,
      r.total hp hd (family_rows hp (hv r h).1) (hw r h).2]
    exact (r.data.value_eq hp (hv r h) (family_rows hp (hv r h).1) L hn hh hc hm hl hb).symm

#print axioms prove

end Result

end Gruppen2048.Binary.Third.Small
