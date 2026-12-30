module

public import Gruppen2048.CubicSmallOrbits

/-! A class certificate and an elementary check on its generators. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Pairing Wide Wide.Three Support

variable {d e n : ℕ} {s : Family d e} {ps : Places} {rs : List ℕ}

theorem classes_total {α : Type} (h : ℕ) {gs : Gens} (hg : Generators s gs)
    (L : List α) (c : α → Cls) (f : α → ℕ) {q : ℕ}
    (hm : ∀ a ∈ L, ∃ P : parent s, Encodes P.val (c a).as ∧ parentScore h P = f a)
    (hn : distinct q 0 ((L.flatMap fun a => (c a).all d gs).map key) = true)
    (hc : Nat.card (parent s) ≤ (L.flatMap fun a => (c a).all d gs).length) :
    parentTotal s h =
      (L.map fun a => ((c a).all d gs).length * f a).sum /
        (L.flatMap fun a => (c a).all d gs).length := by
  let T := L.flatMap fun a => (c a).all d gs
  have ht : ∀ y ∈ T, ∃ P : parent s, Encodes P.val y := by
    intro y hy
    obtain ⟨a,ha,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨P,hP,_⟩ := hm a ha
    obtain ⟨Q,hQ,_⟩ := tree hg h (c a) P hP y hy
    exact ⟨Q,hQ⟩
  have hd : T.Nodup := List.Nodup.of_map _ (distinct_ok q 0 _ hn).1
  obtain ⟨hs,he⟩ := all_scores s h T ht hd hc
  change parentMass s h / Nat.card (parent s) = _
  rw [hs,he]
  refine congrArg (· / T.length) ?_
  unfold T
  rw [List.map_flatMap, flat_sum]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  obtain ⟨P,hP,hf⟩ := hm a ha
  have hh : ((c a).all d gs).map (atElement s h ∘ pick d) =
      ((c a).all d gs).map (fun _ => f a) := by
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨Q,hQ,hv⟩ := tree hg h (c a) P hP y hy
    rw [Function.comp_apply, pick_eq hQ, hv, hf]
  rw [hh,List.map_const',List.sum_replicate,smul_eq_mul]

def inverseOk (d : ℕ) (u v : List ℕ) : Bool :=
  matOk d v && Witness.sameList (comp u v) (units d)

theorem inverse_ok {P : First d} {u v : List ℕ} (hP : Encodes P u)
    (hv : inverseOk d u v = true) : Encodes P⁻¹ v := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hv
  have h := mat_ok h1
  have hc := comp_ok hP h
  rw [Witness.sameList_eq h2] at hc
  have he := encodes_eq hc (units_ok d)
  rwa [← inv_eq_of_mul_eq_one_right he] at h

abbrev Generator := List ℕ × List ℕ × List ℕ

def generatorOk (d e : ℕ) (ps : Places) (rs : List ℕ) (g : Generator) :=
  matOk d g.1 && inverseOk d g.1 g.2.1 && matOk e g.2.2 &&
    quadOk e (coeffWords ps (transpose d g.1)) rs rs g.2.2

def generators (gs : List Generator) : Gens := gs.map fun g => (g.1,g.2.1)

theorem generators_ok (hp : GoodPlaces d n ps) (hr : SolveRows hp s rs)
    {gs : List Generator} (hg : gs.all (generatorOk d e ps rs) = true) :
    Generators s (generators gs) := by
  intro g h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  have hv := List.all_eq_true.mp hg _ hx
  simp only [generatorOk,Bool.and_eq_true] at hv
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hv
  have ha := mat_ok h1
  refine ⟨⟨_,?_⟩,ha,inverse_ok ha h2⟩
  exact (parent_iff s _).mpr ⟨_,quad_ok hp hr hr ha (mat_ok h3) h4⟩

#print axioms classes_total
#print axioms generators_ok

end Gruppen2048.Binary.Third.Small
