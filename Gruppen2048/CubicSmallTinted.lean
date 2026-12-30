module

public import Gruppen2048.CubicSmallInkTest
public import Gruppen2048.Substitution4

/-! The additional invariant distinguishes most parents of type (4,5).
Keep the weighted moment as an explicit checked field in the sort key. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Tint

open Pairing Wide Witness Cover Moment

abbrev Item := Row × ℕ × ℕ × List (ℕ × ℕ) × Bool

def tag (x : Item) := x.2.1 * 2^144 + key x.1

def cached (d : ℕ) (ws : List (ℕ × ℕ)) :=
  ((List.range (2^d)).map fun x => atPoint ws x * (2^36)^x).sum

def palette (x : Item) :=
  if x.2.2.2.2 && !(Nat.beq x.2.2.1 0) then x.2.2.1 else x.1.colors

def check (d n e : ℕ) (ps : Places) (x : Item) :=
  basic d n e (tables d ps) x.1 && Nat.beq (stamp d e x.1) x.2.1 &&
    (Nat.beq x.2.2.1 0 ||
      (weights d e x.1 == x.2.2.2.1 && Nat.beq (cached d x.2.2.2.1) x.2.2.1)) &&
    Nat.beq (chain d (shadeOf (palette x)) (valueOf x.1.words) x.1.deep [0] x.1.steps) x.1.stab

def separate (d _e : ℕ) (_ps : Places) (x y : Item) :=
  !(Nat.beq (tag x) (tag y)) ||
    (!(Nat.beq x.2.2.1 0) && !(Nat.beq y.2.2.1 0) &&
     Cross.different d ⟨x.2.2.1,x.1.words⟩ ⟨y.2.2.1,y.1.words⟩ (x.1.steps.map Prod.fst))

def rows (L : List Item) := L.map (fun x => x.1.rs)

structure Block (d n e : ℕ) (ps : Places) (L : List Item) (a b k : ℕ) : Prop where
  valid : L.all (check d n e ps) = true
  distinct : L.Pairwise fun x y => separate d e ps x y = true
  interval : ∀ x ∈ L, a ≤ tag x ∧ tag x ≤ b
  sum : (L.map fun x => Cover.mass d x.1).sum = k

variable {d n e z : ℕ} {ps : Places} {L R : List Item} {a b c u v w : ℕ}

theorem Block.join (hl : Block d n e ps L a b v) (hr : Block d n e ps R c u w)
    (hlt : b < c) (hab : a ≤ b) (hcu : c ≤ u) : Block d n e ps (L++R) a u (v+w) := by
  constructor
  · rw [List.all_append,hl.valid,hr.valid]; rfl
  · rw [List.pairwise_append]
    refine ⟨hl.distinct,hr.distinct,?_⟩
    intro x hx y hy
    have hn : tag x ≠ tag y := ne_of_lt
      (((hl.interval _ hx).2.trans_lt hlt).trans_le (hr.interval _ hy).1)
    have hne := Bool.eq_false_iff.mpr (fun z : Nat.beq (tag x) (tag y) = true => hn (Nat.beq_eq.mp z))
    rw [separate,hne]
    rfl
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨(hl.interval _ hx).1,(hl.interval _ hx).2.trans (hlt.le.trans hcu)⟩
    · exact ⟨hab.trans (hlt.le.trans (hr.interval _ hx).1),(hr.interval _ hx).2⟩
  · rw [List.map_append,List.sum_append,hl.sum,hr.sum]

set_option maxHeartbeats 80000 in
theorem separate_sound {x y : Item} {s t : Family d e} (hg : GoodPlaces d n ps)
    (hd0 : d ≤ 6) (hx : SolveRows hg s x.1.rs) (hy : SolveRows hg t y.1.rs)
    (ha : Module.finrank F (solveSpace s) = x.1.dim)
    (hb : Module.finrank F (solveSpace t) = y.1.dim)
    (hc : cubes s = x.1.sig) (hf : cubes t = y.1.sig)
    (hm : x.2.1 = moment s) (hn : y.2.1 = moment t)
    (hi : x.2.2.1 = 0 ∨ ink d e x.1 = x.2.2.1) (hj : y.2.2.1 = 0 ∨ ink d e y.1 = y.2.2.1)
    (hk : basic d n e (tables d ps) x.1 = true) (hl : basic d n e (tables d ps) y.1 = true)
    (hs : separate d e ps x y = true) (P : First d) :
    movedSpace P (middleSpace s) ≠ middleSpace t := by
  intro he
  have eq1 : x.1.dim = y.1.dim := by
    rw [← ha,← hb,← dimT_middle,← dimT_middle,← he,dimT_moved]
  have eq2 := hc.symm.trans ((cubes_eq P he).trans hf)
  have eq4 : tag x = tag y := by
    rw [tag,tag,hm,hn,moment_move P he,key,key,eq1,eq2]
  rw [separate,eq4,show Nat.beq (tag y) (tag y) = true from Nat.beq_eq.mpr rfl] at hs
  simp only [Bool.not_true,Bool.false_or] at hs
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff] at hs
  have move {r : Row} {f : Family d e} (hu : SolveRows hg f r.rs)
      (hv : basic d n e (tables d ps) r = true) :
      Matches ⟨ink d e r,r.words⟩ f := by
    have hc := colored_ok hg hd0 hu hv
    simp only [basic,Bool.and_eq_true,Nat.beq_eq] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,h2⟩,_⟩,_⟩,_⟩,_⟩ := hv
    rw [← sameList_eq h2]
    exact hc
  have l := move hx hk
  have r := move hy hl
  rw [hi.resolve_left (fun h => hs.1.1 (Nat.beq_eq.mpr h))] at l
  rw [hj.resolve_left (fun h => hs.1.2 (Nat.beq_eq.mpr h))] at r
  exact ink_different l r hs.2 P he

#print axioms separate_sound

end Gruppen2048.Binary.Third.Small.Tint
