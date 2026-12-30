module
public import Gruppen2048.FlatVLimits

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

structure Geo where
  len : ℕ
  marked : ℕ
  table : ℕ
  rows : ℕ

namespace Geo
variable {i : Index} (g : Geo)

def row (x : ℕ) := (g.rows >>> (x*64)) % 2^64
def prod (x y : ℕ) := (g.table >>> ((x*g.len+y)*6)) % 64

def Edge (g : Geo) (x y : ℕ) := (g.row x).testBit y = true

instance (x y : ℕ) : Decidable (g.Edge x y) := by unfold Edge;infer_instance
instance (x y : Addr i) : Decidable (occupied x y) := by unfold occupied;infer_instance

def Compare (x y : Addr i) :=
  (score x ≤ score y → x.val ≤ y.val) ∧
  (occupied x y → score y ≤ score (composeAt x y) →
    g.Edge x.val y.val ∧ g.prod x.val y.val = (composeAt x y).val)

instance (x y : Addr i) : Decidable (g.Compare x y) := by unfold Compare;infer_instance

def Range (i : Index) (lo hi : ℕ) := ∀ x : Addr i, lo ≤ x.val → x.val < hi →
  (x.val < g.len ∧ (markedBit x ≠ 0 → g.marked.testBit x.val = true)) ∧ ∀ y, g.Compare x y

instance (i : Index) (lo hi : ℕ) : Decidable (g.Range i lo hi) := by unfold Range;infer_instance

abbrev Good (i : Index) := g.Range i 0 (book i).len

theorem Range.join {g : Geo} {lo mid hi} (a : g.Range i lo mid) (b : g.Range i mid hi) :
    g.Range i lo hi := by
  intro x hx hx'
  by_cases hh : x.val < mid
  · exact a x hx hh
  exact b x (le_of_not_gt hh) hx'

def Sieve (x y z : ℕ) := x < g.len ∧ y < g.len ∧ z < g.len ∧ x ≤ y ∧ y ≤ z ∧
  (g.marked.testBit x = true ∨ g.marked.testBit y = true ∨ g.marked.testBit z = true) ∧
  g.Edge x y ∧ g.Edge x z ∧ g.Edge y z ∧ g.Edge (g.prod x y) z

theorem sift {x y z : Addr i} (h : g.Good i) (u : Limits x y z) : g.Sieve x.val y.val z.val := by
  have hh (a : Addr i) := h a (Nat.zero_le _) a.isLt
  have hv := ((hh x).2 y).2 u.rx.1 u.rx.2
  refine ⟨(hh x).1.1,(hh y).1.1,(hh z).1.1,((hh x).2 y).1 u.xy,((hh y).2 z).1 u.yz,
    u.nz.imp (hh x).1.2 (Or.imp (hh y).1.2 (hh z).1.2),hv.1,
    (((hh x).2 z).2 u.rz.1 u.rz.2).1,(((hh y).2 z).2 u.ry.1 u.ry.2).1,?_⟩
  rw [hv.2]
  exact (((hh (composeAt x y)).2 z).2 u.ru.1 u.ru.2).1

end Geo
end Gruppen2048.Flat.V
