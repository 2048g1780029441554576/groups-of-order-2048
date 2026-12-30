module

public import Gruppen2048.LayerRootRowSwitchPlane

/-! Compose individual counts without re-evaluating the triangular trees. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

open Switch Eval

def Priced (s : System) (v : ℕ) := s.valid = true ∧ s.compute = v

theorem quoteTree (s : System) (v : ℕ)
    (h : (s.valid && (s.compute == v)) = true) : Priced s v := by
  simpa only [Priced,Bool.and_eq_true,beq_iff_eq] using h

theorem fork {u : List ℕ} {rs : List (List ℕ)} {b c a d : ℕ} {xs : List ℕ}
    (l : splitCount rs b xs = a)
    (r : splitCount rs (b ^^^ c) (addRow u xs) = d) :
    splitCount (u::rs) b (c::xs) = a + d := by
  rw [splitCount_cons,l,r]

theorem quoteSplit (s : System) (v a b : ℕ)
    (h : s.valid = true) (ha : splitCount s.rows s.b s.cols = a)
    (hb : s.bad = b) (he : 2 ^ s.scale * (a - b) = v) : Priced s v := by
  exact ⟨h,by rw [System.compute,ha,hb,he]⟩

theorem quoteOne {s : System} {v : ℕ} (h : Priced s v) :
    Cut.compute (.one s) = v := h.2

theorem quoteTwo {s l r e o : System} {a b c d f : ℕ}
    (hs : Priced s a) (hl : Priced l b) (hr : Priced r c) (he : Priced e d)
    (ho : Priced o f) :
    Cut.compute (.two s l r e o) = a + 2*f - (b+c+d) := by
  simp only [Cut.compute,Cut.apply,hs.2,hl.2,hr.2,he.2,ho.2]

def sumTrials (ts : List Trial) := (ts.map (fun t => t.cut.compute)).sum

theorem trialCons (r : List ℕ) (c : ℕ) {z : Cut} {ts : List Trial} {a b : ℕ}
    (h : z.compute = a) (ht : sumTrials ts = b) :
    sumTrials (⟨r,c,z⟩::ts) = a + b := by
  change z.compute + sumTrials ts = _
  rw [h,ht]

def sumClasses (cs : List Class) := (cs.map (Class.weighted Cut.compute)).sum

theorem classCons (p w : ℕ) {ts : List Trial} {cs : List Class} {a b : ℕ}
    (h : sumTrials ts = a) (ht : sumClasses cs = b) :
    sumClasses (⟨p,w,ts⟩::cs) = w * a + b := by
  change w * sumTrials ts + sumClasses cs = _
  rw [h,ht]

def summary (m : Mark) (a t : ℕ) :=
  decide (1 ≤ m.rank ∧ m.rank ≤ 3 ∧ 0 < m.divisor) &&
  ((m.classes.map Class.weight).sum == m.order) &&
  m.classes.all (Class.valid m.extra) && (a == m.divisor * t)

theorem quoteMark (m : Mark) (a v : ℕ) (h : sumClasses m.classes = a)
    (ht : summary m a v = true) : m.test v = true := by
  have hc : m.cost = a := h
  rw [Mark.test,hc]
  exact ht

structure Checked (ms : List Mark) (v : ℕ) : Prop where
  valid : ∀ m ∈ ms, ∃ t, m.test t = true
  amount : total ms = v

namespace Checked

theorem nil : Checked [] 0 := ⟨by simp,rfl⟩

theorem cons {m : Mark} {ms : List Mark} {a b : ℕ}
    (h : m.test a = true) (ht : Checked ms b) : Checked (m::ms) (a+b) := by
  refine ⟨?_,join h ht.amount⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact ⟨a,h⟩
  · exact ht.valid x hx

theorem append {ms ns : List Mark} {a b : ℕ} (h : Checked ms a) (ht : Checked ns b) :
    Checked (ms ++ ns) (a+b) := by
  refine ⟨?_,?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (h.valid x) (ht.valid x)
  · rw [← h.amount,← ht.amount]
    simp only [total,List.map_append,List.sum_append]

end Checked

#print axioms quoteTree
#print axioms fork
#print axioms quoteSplit
#print axioms quoteMark
#print axioms Checked.cons
#print axioms Checked.append

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
