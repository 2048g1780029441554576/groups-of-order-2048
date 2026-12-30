module

public import Gruppen2048.CubicSmallShiftScore

/-! A class certificate independent of the enumeration used to find its value. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Pairing Wide Wide.Three Support Packed

variable {d n e h m t w z : ℕ} {ps : Places} {s : Family d e} {rs : List ℕ}
    {D : Data n t} {R : Ticket}

def Verified (hp : GoodPlaces d n ps) (e h : ℕ) (rs : List ℕ) (R : Ticket) (z : ℕ) : Prop :=
  ∀ s : Family d e, SolveRows hp s rs →
    ∃ P : parent s, Encodes P.val R.cls.as ∧ parentScore h P = z

namespace Shift

def Valid (D : Data n t) (d e m : ℕ) (ps : Places) (gs : List ℕ) : Prop :=
  n = boundedRank n (extra n ps gs D.rows) + m ∧
  (∀ r ∈ extra n ps gs D.rows, applyBits (List.ofFn D.projection) r = 0) ∧
  boundedRank m (List.ofFn D.projection) = m ∧
  solveDim d (solveTable d ps) D.rows = t ∧
  boundedRank ((d+1)*e) (List.ofFn D.basis) = t ∧
  (∀ a, applyBits (compatibility d e ps D.rows) (D.basis a) = 0) ∧
  (∀ i k a, shearTable d e ps D.projection D.basis i k a < 2^m)

instance (D : Data n t) (d e m : ℕ) (ps : Places) (gs : List ℕ) :
    Decidable (Valid D d e m ps gs) := by
  unfold Valid
  infer_instance

def weights (D : Data n t) (d e m : ℕ) (ps : Places) (L : List (Shape h t)) :=
  ((Shape.allRows L).map fun u => linearValue (m*h)
    ((columns (shearTable d e ps D.projection D.basis)).map (mix (u.maskList m)))).sum

theorem batch_eq {gs : List ℕ} (hv : Valid D d e m ps gs)
    (L : List (Shape h t)) (hr : m*h ≤ w) (hl : d*e ≤ w)
    (hb : size (L.map Shape.chart) * 2^(d*e) < base w - 1) :
    weights D d e m ps L = D.value d e m w ps L := by
  let ys := shearTable d e ps D.projection D.basis
  have he : (columns ys).length = d*e := by
    simp [columns,List.length_flatten,List.sum_ofFn]
  have hw : ∀ u ∈ columns ys, ∀ y ∈ u, y < 2^m := by
    intro u hu y hy
    obtain ⟨i,k,rfl⟩ := (column_mem ys).mp hu
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hy
    exact hv.2.2.2.2.2.2 i k a
  exact (Shape.packed_sum L (columns ys) hr (he.trans_le hl) hw (by rw [he]; exact hb)).symm

theorem append (D : Data n t) (d e m : ℕ) (ps : Places) (L K : List (Shape h t)) :
    weights D d e m ps (L++K) = weights D d e m ps L + weights D d e m ps K := by
  simp only [weights,Shape.allRows,List.flatMap_append,List.map_append,List.sum_append]

theorem certified (hp : GoodPlaces d n ps)
    (hv : Valid D d e m ps (transpose d R.move.pc))
    (ht : R.ready d e t n ps D.rows = true) (hu : R.inverse = units t)
    (L : List (Shape h t)) (hn : (L.map Shape.p).Nodup) (hh : h ≤ t)
    (hc : size (L.map Shape.chart) = frames t h / frames h h)
    (ha : weights D d e m ps L = z) : Verified hp e h D.rows R z := by
  intro s hr
  obtain ⟨M,P,Y,hg,hP,hY⟩ := R.realize hp hr ht
  refine ⟨⟨P,hg.parent⟩,hP,?_⟩
  rw [hu] at hY
  have he : Y⁻¹ = 1 := encodes_eq hY (units_ok t)
  have hi := Charts.inv_good M hg
  rw [he] at hi
  obtain ⟨hd,hk,hx,ht',hf,hb,hy⟩ := hv
  obtain ⟨C,hC⟩ := scalar_basis hp hr D.basis ht' hf hb
  obtain ⟨hs,hπ⟩ := quotient_ok hp hr (transpose_dual hP) D.projection hd hk hx
  let ys := shearTable d e ps D.projection D.basis
  have hys : Shears C (quotient hp D.projection m) ys := by
    intro i k a
    refine ⟨hy i k a,?_⟩
    rw [hC,shear_eval]
    rfl
  rw [← parentScore_inv,Shape.score_eq C L hn hh hc,← ha]
  exact congrArg List.sum (List.map_congr_left fun u _ => value M hi _ hs hπ C ys hys u)

#print axioms certified

end Shift

end Gruppen2048.Binary.Third.Small
