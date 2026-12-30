module

public import Gruppen2048.QuarticFlatBurnside

/-! Kernel evaluation of the orbit count, using only the certified
representatives of GL(6,2) and GL(2,2). -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

def wordRow (n m : ℕ) (g s : List ℕ) (w : ℕ) :=
  ((matrices2.zip weights2).map fun y => w * y.2 * countWords n m g s y.1).sum

def wordMass (n m : ℕ) (gs ss : List (List ℕ)) (ws : List ℕ) :=
  (((gs.zip ss).zip ws).map (fun x => wordRow n m x.1.1 x.1.2 x.2)).sum

variable {n m : ℕ} {ps : Places}

theorem wordRow_eq (hp : GoodPlaces n m ps) {g : List ℕ} (hg : GoodMatrix n g)
    (hs : (substitute n ps g).length = m ∧ ∀ x ∈ substitute n ps g, x < 2 ^ m) (w : ℕ) :
    wordRow n m g (substitute n ps g) w =
      ((representatives 2 matrices2 weights2).map
        (fun y => w * y.2 * points (decode n g) y.1)).sum := by
  rw [wordRow,representatives,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  exact congrArg (fun t => w * y.2 * t)
    (countWords_eq hg (matrices_good2 _ (List.of_mem_zip hy).1) hp hs)

theorem wordMass_eq (gs : List (List ℕ)) (ws : List ℕ)
    (hp : GoodPlaces n m ps) (hg : ∀ g ∈ gs, GoodMatrix n g)
    (hs : ∀ s ∈ gs.map (substitute n ps), s.length = m ∧ ∀ x ∈ s, x < 2 ^ m) :
    wordMass n m gs (gs.map (substitute n ps)) ws =
      weighted (representatives n gs ws) (representatives 2 matrices2 weights2) := by
  induction gs generalizing ws with
  | nil => simp [wordMass,weighted,representatives]
  | cons g gs ih =>
    cases ws with
    | nil => simp [wordMass,weighted,representatives]
    | cons w ws =>
      simp only [List.map_cons,List.forall_mem_cons] at hg hs
      have hh := ih ws hg.2 hs.2
      have he := wordRow_eq hp hg.1 hs.1 w
      simp only [wordMass,weighted,representatives,List.map_cons,List.zip_cons_cons,List.sum_cons]
        at hh he ⊢
      rw [he,hh]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem words6 : wordMass 6 21 matrices6 sub6 weights6 = 24190451712000 := by decide +kernel

theorem orbits6 : Nat.card (Orbits 6) = 200 := by
  have he := weighted_eq reps6 reps2
  rw [← wordMass_eq matrices6 weights6 places_good6 matrices_good6
    (by rw [subst6]; exact sub_bound6),subst6,words6,
    show frames 6 6 * frames 2 2 = 120952258560 from by decide +kernel] at he
  omega

end Gruppen2048.Binary.Fourth.Flat
