module

public import Gruppen2048.CubicWideBank

/-! Local certificates and concatenation rules for the two-layer evaluator. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Two

open Pairing

variable {r n : ℕ} {as : List ℕ} {us : List Test} {x : Cell} {p q l k v w : ℕ}

abbrev Chunk (r n : ℕ) (as : List ℕ) (x : Cell) (p l v : ℕ) (xs : List Alias) :=
  xs.map Alias.src = (List.range' p l).map (applyBits x.ws) ∧
  (∀ a ∈ xs, a.Good r n as x.cs ∧ a.dst ∈ x.ys) ∧ Alias.total xs = v

def Piece (r n : ℕ) (as : List ℕ) (x : Cell) (p l v : ℕ) :=
  ∃ xs, Chunk r n as x p l v xs

theorem join (a : Piece r n as x p l v) (b : Piece r n as x (p+l) k w) :
    Piece r n as x p (l+k) (v+w) := by
  obtain ⟨xs,he,ha,ht⟩ := a
  obtain ⟨ys,hf,hb,hu⟩ := b
  refine ⟨xs ++ ys,?_,?_,?_⟩
  · rw [List.map_append,he,hf,← List.map_append,List.range'_append_1]
  · exact fun a h => (List.mem_append.mp h).elim (ha a) (hb a)
  · rw [← ht,← hu,Alias.total,Alias.total,Alias.total,List.map_append,List.sum_append]

theorem covered (a : Piece r n as x 0 (2^x.ws.length) x.total) :
    ∃ xs, x.covered r n as xs := by
  obtain ⟨xs,he,ha,ht⟩ := a
  exact ⟨xs,⟨by rw [List.range_eq_range']; exact he,ha⟩,ht⟩

abbrev Tested (r n : ℕ) (as : List ℕ) (us : List Test) (x : Cell) (ys : List (ℕ × ℕ)) :=
  ∀ y ∈ ys, run r n as x.cs us y.1 = y.2

theorem combine {ys zs : List (ℕ × ℕ)} (a : Tested r n as us x ys) (b : Tested r n as us x zs) :
    Tested r n as us x (ys ++ zs) := fun y h => (List.mem_append.mp h).elim (a y) (b y)

def Verified (r n : ℕ) (as : List ℕ) (us : List Test) (x : Cell) :=
  x.valid r n as ∧ (∃ xs, x.covered r n as xs) ∧ x.checked r n as us

variable {I : Type} {s : Family (r+n) 2}
  {a : I → First r} (D : BlockData s (Three.coords r n) a)

structure Row where
  top : List ℕ
  tests : List Test
  cells : List Cell

def Row.result (r n : ℕ) (x : Row) := (x.cells.map (Cell.result r n)).sum

def Row.ok (r n : ℕ) (cs : List (List ℕ)) (ws : List ℕ) (x : Row) :=
  x.cells.map Cell.key = cs.zip ws ∧ ∀ c ∈ x.cells, Verified r n x.top x.tests c

theorem row (i : I) (y : Row) (ha : Encodes (a i) y.top)
    (hu : Model D i y.top y.tests) {cs : List (List ℕ)} {ws : List ℕ}
    (hv : y.ok r n cs ws) :
    ((representatives n cs ws).map (fun p => p.2 * D.lowerSum 2 i p.1)).sum = y.result r n := by
  rw [representatives,← hv.1,List.map_map,List.map_map,Row.result]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  obtain ⟨h1,h2,h3⟩ := hv.2 c hc
  exact single D i ha hu c h1 h2 h3

variable [Fintype I]

def result (r n : ℕ) (ys : I → Row) :=
  (∑ i, (ys i).result r n) / (Fintype.card I * (frames n n * 2^(r*n)))

theorem complete {cs : List (List ℕ)} {ws : List ℕ}
    (hc : ClassList (representatives n cs ws)) (ys : I → Row)
    (ha : ∀ i, Encodes (a i) (ys i).top)
    (hu : ∀ i, Model D i (ys i).top (ys i).tests) (hv : ∀ i, (ys i).ok r n cs ws) :
    parentTotal s 2 = result r n ys := by
  rw [parentTotal,D.parentMass_eq 2 hc,D.parent_card_eq,result]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => row D i _ (ha i) (hu i) (hv i))

#print axioms complete

end Gruppen2048.Binary.Third.Wide.Two
