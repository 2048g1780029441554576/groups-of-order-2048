module

public import Gruppen2048.LayerSwitchPlane
public import Gruppen2048.LayerSwitchTotal

/-! Count the five restrictions for a two-dimensional extension. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

open Switch Third

inductive Cut where
  | one (s : System)
  | two (all left right equal origin : System)

namespace Cut

def apply (f : System → ℕ) : Cut → ℕ
  | .one s => f s
  | .two a l r e o => f a + 2 * f o - (f l + f r + f e)

def valid : Cut → Bool
  | .one s => s.valid
  | .two a l r e o => a.valid && l.valid && r.valid && e.valid && o.valid

noncomputable def points := apply System.solutions
def compute := apply System.compute

theorem correct (z : Cut) (h : z.valid = true) : z.points = z.compute := by
  cases z with
  | one s => exact s.correct h
  | two a l r e o =>
    simp only [valid,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨ha,hl⟩,hr⟩,he⟩,ho⟩ := h
    simp only [points,compute,apply,a.correct ha,l.correct hl,r.correct hr,e.correct he,o.correct ho]

theorem plane {S : Type} [Fintype S] {n : ℕ} (x y : S → Vec n)
    {a l r e o : System} (ha : a.solutions = Nat.card S)
    (hl : l.solutions = Nat.card {s // x s = 0})
    (hr : r.solutions = Nat.card {s // y s = 0})
    (he : e.solutions = Nat.card {s // x s = y s})
    (ho : o.solutions = Nat.card {s // x s = 0 ∧ y s = 0}) :
    (two a l r e o).points = Nat.card {s // independent (x s) (y s)} := by
  simp only [points,apply,ha,hl,hr,he,ho,← plane_count x y]
  omega

end Cut

structure Trial where
  matrix : List ℕ
  bits : ℕ
  cut : Cut

def schedule (w : ℕ) : List (List ℕ × ℕ) :=
  let matrices := match w with
    | 0 => [[]]
    | 1 => [[1]]
    | _ => [[1,2],[1,3],[2,1],[2,3],[3,1],[3,2]]
  matrices.flatMap fun r => (List.range (2^w)).map fun c => (r,c)

structure Class where
  rep : ℕ
  weight : ℕ
  trials : List Trial

namespace Class

def valid (w : ℕ) (c : Class) : Bool :=
  (c.trials.map (fun t => (t.matrix,t.bits)) == schedule w) &&
    c.trials.all (fun t => t.cut.valid && match t.cut with
      | .one _ => decide (w < 2)
      | .two .. => w == 2)

def weighted (f : Cut → ℕ) (c : Class) :=
  c.weight * (c.trials.map fun t => f t.cut).sum

theorem correct {w : ℕ} {c : Class} (h : c.valid w = true) :
    c.weighted Cut.points = c.weighted Cut.compute := by
  unfold weighted
  congr 2
  apply List.map_congr_left
  intro t ht
  exact t.cut.correct (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 t ht)).1

end Class

structure Mark where
  key : ℕ
  alt : ℕ
  rank : ℕ
  chi : ℕ
  order : ℕ
  shearBits : ℕ
  classes : List Class

namespace Mark

def extra (m : Mark) := 3 - m.rank
def divisor (m : Mark) := m.order * 2^m.shearBits * (schedule m.extra).length
def cost (m : Mark) := (m.classes.map (Class.weighted Cut.compute)).sum
noncomputable def points (m : Mark) := (m.classes.map (Class.weighted Cut.points)).sum

def test (m : Mark) (s : ℕ) :=
  decide (1 ≤ m.rank ∧ m.rank ≤ 3 ∧ 0 < m.divisor) &&
  ((m.classes.map Class.weight).sum == m.order) &&
  m.classes.all (Class.valid m.extra) && (m.cost == m.divisor * s)

theorem correct {m : Mark} {s : ℕ} (h : m.test s = true) :
    0 < m.divisor ∧ (m.classes.map Class.weight).sum = m.order ∧ m.points = m.divisor * s := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨_,_,hd⟩,hw⟩,hc⟩,hs⟩ := h
  refine ⟨hd,hw,Eq.trans ?_ hs⟩
  unfold points cost
  congr 1
  exact List.map_congr_left fun c hmem => Class.correct (hc c hmem)

end Mark

noncomputable def total (ms : List Mark) :=
  (ms.map (fun m => m.points / m.divisor)).sum

theorem join {m : Mark} {ms : List Mark} {s t : ℕ}
    (h : m.test s = true) (ht : total ms = t) : total (m::ms) = s+t := by
  obtain ⟨hd,_,he⟩ := Mark.correct h
  change m.points / m.divisor + total ms = _
  rw [ht,he,Nat.mul_div_cancel_left _ hd]

#print axioms Cut.plane
#print axioms Mark.correct
#print axioms join

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
