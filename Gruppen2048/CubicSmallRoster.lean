module

public import Gruppen2048.CubicSmallCover

/-! Join locally sorted blocks and discard exactly the rows whose
solution space is too small to contain a plane of the required height. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Cover

open Pairing Wide Moment Witness

variable {d n e h k a b c u v w : ℕ} {ps : Places} {L R : List Row}

structure Roster (d n e : ℕ) (ps : Places) (L : List Row) (a b k : ℕ) : Prop where
  checked : L.all (checkRow d n e (tables d ps)) = true
  separated : L.Pairwise fun x y => apart d ps x y = true
  interval : ∀ x ∈ L, a ≤ key x ∧ key x ≤ b
  sum : (L.map (mass d)).sum = k

namespace Roster

theorem join (hl : Roster d n e ps L a b v) (hr : Roster d n e ps R c u w)
    (hlt : b < c) (hab : a ≤ b) (hcu : c ≤ u) : Roster d n e ps (L++R) a u (v+w) := by
  constructor
  · rw [List.all_append,hl.checked,hr.checked]; rfl
  · rw [List.pairwise_append]
    refine ⟨hl.separated,hr.separated,?_⟩
    intro x hx y hy
    have hn : key x ≠ key y := ne_of_lt
      (((hl.interval _ hx).2.trans_lt hlt).trans_le (hr.interval _ hy).1)
    have hne : Nat.beq (key x) (key y) = false := Bool.eq_false_iff.mpr (fun z => hn (Nat.beq_eq.mp z))
    rw [apart,hne]
    rfl
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := hl.interval _ hx
      omega
    · have := hr.interval _ hx
      omega
  · rw [List.map_append,List.sum_append,hl.sum,hr.sum]

theorem good {x : Row} (hx : checkRow d n e (tables d ps) x = true) :
    GoodRows e n x.rs ∧ solveDim d (solveTable d ps) x.rs = x.dim := by
  simp only [checkRow,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,List.all_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,_⟩,_⟩,_⟩,_⟩,_⟩,h9⟩,_⟩ := hx
  exact ⟨⟨h1,h2,h3⟩,h9⟩

def active (h : ℕ) (L : List Row) : List (List ℕ) :=
  (L.filter fun x => Nat.ble h x.dim).map Row.rs

theorem discard (hp : GoodPlaces d n ps) (hL : L.all (checkRow d n e (tables d ps)) = true) :
    ((L.map Row.rs).map (contribution hp e h)).sum =
      ((active h L).map (contribution hp e h)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.all_cons,Bool.and_eq_true] at hL
    obtain ⟨hg,hd⟩ := good hL.1
    have hh := ih hL.2
    unfold active at hh ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,hh,List.filter_cons]
    split
    · rfl
    · next hn =>
      have hz : Result hp e h [x.rs] 0 := Result.zero hp
        (by simpa using hg) (by simpa [hd] using lt_of_not_ge (mt Nat.ble_eq.mpr hn))
      have he : contribution hp e h x.rs = 0 := by simpa using hz.2
      rw [he,zero_add]

theorem enumerate (hp : GoodPlaces d n ps) (he : e ≤ n) (hd : d ≤ 6)
    (hs : d+e+h = 11) (hd' : 0 < d) (he' : 0 < e) (hh : 0 < h)
    (hr : Roster d n e ps L a b k) (hm : frames n e / frames e e ≤ k) :
    profileCount [d,e,h] = ((active h L).map (contribution hp e h)).sum := by
  apply profile hp he hd hs hd' he' hh L hr.checked hr.separated (hr.sum.symm ▸ hm)
  refine ⟨?_,discard hp hr.checked⟩
  intro r h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact (good (List.all_eq_true.mp hr.checked x hx)).1

#print axioms enumerate

end Roster

end Gruppen2048.Binary.Third.Small.Cover
