module

public import Gruppen2048.CubicWideSum
public import Gruppen2048.CubicWideFormula

/-! The two profiles with e = 2 reduce to only 20 and 2 stabilizer
masses, respectively. Their affine terms still have to be evaluated. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Pairing

variable {d m e h : ℕ} {ps : Places} {rs : List (List ℕ)}

noncomputable instance idxFintype (rs : List (List ℕ)) : Fintype (Idx rs) :=
  Fintype.ofList rs.attach (fun x => List.mem_attach _ x)

theorem planes_card (s : Family d e) (h : ℕ) (hh : h ≤ Module.finrank F (solveSpace s)) :
    Nat.card (Planes s h) = frames (Module.finrank F (solveSpace s)) h / frames h h := by
  let : AddCommGroup (solveSpace s) :=
    @Submodule.addCommGroup F (Scalars d e) _ Prod.instAddCommGroup _ (solveSpace s)
  rw [← Interval.planes_id (V := solveSpace s) h hh]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun U =>
    ⟨fun hU => ⟨Interval.stable_id U,hU⟩,fun hU => hU.2⟩

theorem index_sum (hn : rs.Nodup) (f : List ℕ → ℕ) :
    (∑ i : Idx rs, f i.val) = (rs.map f).sum := by
  have ha : (rs.attach.map Subtype.val) = rs := by simp
  have hx : rs.attach.Nodup := List.Nodup.of_map Subtype.val (by rw [ha]; exact hn)
  have he : (rs.attach.toFinset : Finset (Idx rs)) = Finset.univ := by
    ext x
    simp
  rw [← he,List.sum_toFinset _ hx]
  simpa only [List.map_map,Function.comp_def] using
    congrArg (fun l : List (List ℕ) => (l.map f).sum) ha

def numPlanes (d h : ℕ) (tb : List (List ℕ)) (r : List ℕ) : ℕ :=
  frames (solveDim d tb r) h / frames h h

theorem numPlanes_eq (hp : GoodPlaces d m ps) (hg : ∀ r ∈ rs, GoodRows e m r)
    (hn : rs.Nodup) (hh : ∀ r ∈ rs, h ≤ solveDim d (solveTable d ps) r) :
    (∑ i : Idx rs, Nat.card (Planes (family hp (hg i.val i.property)) h)) =
      (rs.map (numPlanes d h (solveTable d ps))).sum := by
  rw [← index_sum hn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr := solve_finrank_dim hp (family_rows hp (hg i.val i.property))
  rw [planes_card _ _ ((hh i.val i.property).trans_eq hr.symm),hr]
  rfl

def rows623 : List (List ℕ) := [[1,2],[2,4]]

theorem good623 : ∀ r ∈ rows623, GoodRows 2 21 r := by decide +kernel

noncomputable def family722 (j : Idx planes7) : Family 7 2 :=
  family places_good7 (cover7.2.2.2 j.val j.property)

noncomputable def family623 (j : Idx rows623) : Family 6 2 :=
  family places_good6 (good623 j.val j.property)

theorem profile722 : profileCount [7,2,2] = ∑ j : Idx planes7, parentTotal (family722 j) 2 :=
  profile_rows (by decide) (by decide) (by decide) (by decide)
    places_good7 cover7.2.2.2 separated7 eight

theorem profile623 : profileCount [6,2,3] = ∑ j : Idx rows623, parentTotal (family623 j) 3 :=
  profile_rows (by decide) (by decide) (by decide) (by decide)
    places_good6 good623 separated6 two

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem terms722 : (∑ j : Idx planes7, Nat.card (Planes (family722 j) 2)) = 20 := by
  have hh : ∀ r ∈ planes7, 2 ≤ solveDim 7 (solveTable 7 places7) r := by
    rw [solveTable7_eq]
    decide +kernel
  unfold family722
  rw [numPlanes_eq places_good7 cover7.2.2.2 (by decide +kernel) hh,solveTable7_eq]
  decide +kernel

theorem terms623 : (∑ j : Idx rows623, Nat.card (Planes (family623 j) 3)) = 2 := by
  have hh : ∀ r ∈ rows623, 3 ≤ solveDim 6 (solveTable 6 places6) r := by
    rw [solveTable6_eq]
    decide +kernel
  unfold family623
  rw [numPlanes_eq places_good6 good623 (by decide +kernel) hh,solveTable6_eq]
  decide +kernel

#print axioms profile722
#print axioms profile623
#print axioms terms722
#print axioms terms623

end Gruppen2048.Binary.Third.Wide
