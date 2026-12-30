module
public import Gruppen2048.FlatVForest

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

structure Route where
  dest : Point
  shift : Form
  witness : ProofRow

namespace Route
variable (r : Route)

def works (p : Point) := r.witness.check (r.dest,r.shift) (p,0)
instance (p : Point) : Decidable (r.works p) := by unfold works;infer_instance

def step (q : Form) := change6 r.shift (r.witness.cols.pull r.dest.s (unpack6 q))

theorem same {p : Point} (h : r.works p) (q : Form) :
    label (r.dest,r.step q) = label (p,q) := (r.witness.use h).all q

end Route

structure Plan where
  parent : Point → Option Route
  valid : ∀ p r, parent p = some r → r.works p

namespace Plan
variable (t : Plan)

def advance (u : Param) : Param :=
  match t.parent u.1 with
  | none => u
  | some r => (r.dest,r.step u.2)

def land : ℕ → Param → Param
  | 0,u => u
  | n+1,u => land n (t.advance u)

theorem advance_ok (u : Param) : label (t.advance u) = label u := by
  unfold advance
  split
  · rfl
  next r h => exact r.same (t.valid _ _ h) _

theorem land_ok (n : ℕ) (u : Param) : label (t.land n u) = label u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => exact (ih (t.advance u)).trans (t.advance_ok u)

def root (u : Param) := t.parent u.1 = none
def settles := ∀ p : Point, t.root (t.land 7 (p,0))

theorem ignores (n : ℕ) {u v : Param} (h : u.1 = v.1) : (t.land n u).1 = (t.land n v).1 := by
  induction n generalizing u v with
  | zero => exact h
  | succ n ih =>
    apply ih
    unfold advance
    rw [h]
    split
    · exact h
    rfl

theorem settle (h : t.settles) (u : Param) : t.root (t.land 7 u) := by
  unfold root
  rw [t.ignores 7 (u:=u) (v:=(u.1,0)) rfl]
  exact h u.1

def edge (a b : Param) := ∃ (r : Route) (p : Point) (q : Form), r.works p ∧
  a = t.land 7 (p,q) ∧ b = t.land 7 (r.dest,r.step q)

theorem edge_ok {a b : Param} (h : t.edge a b) : label a = label b := by
  obtain ⟨r,p,q,h,rfl,rfl⟩ := h
  rw [t.land_ok,t.land_ok,r.same h]

structure Paths (t : Plan) (rep : Fin 36047 → Param) where
  distance : Param → ℕ
  descend : ∀ a, t.root a → (∃ i, a = rep i) ∨ ∃ b,
    distance b < distance a ∧ (t.edge a b ∨ t.edge b a)

theorem Paths.cover {t : Plan} {rep : Fin 36047 → Param}
    (d : t.Paths rep) (h : t.settles) : Function.Surjective (label ∘ rep) := by
  have aux (a : Param) (ha : t.root a) : ∃ i, label (rep i) = label a := by
    induction a using WellFounded.induction (measure d.distance).wf with
    | h a ih =>
      rcases d.descend a ha with ⟨i,rfl⟩|⟨b,hb,he⟩
      · exact ⟨i,rfl⟩
      have hh : t.root b ∧ label b = label a := by
        rcases he with he|he
        · refine ⟨?_,(t.edge_ok he).symm⟩
          obtain ⟨_,_,_,_,_,rfl⟩ := he
          exact t.settle h _
        refine ⟨?_,t.edge_ok he⟩
        obtain ⟨_,_,_,_,rfl,_⟩ := he
        exact t.settle h _
      obtain ⟨i,hi⟩ := ih b hb hh.1
      exact ⟨i,hi.trans hh.2⟩
  intro k
  obtain ⟨u,hu⟩ := label_onto k
  obtain ⟨i,hi⟩ := aux _ (t.settle h u)
  exact ⟨i,hi.trans ((t.land_ok _ _).trans hu)⟩

end Plan
#print axioms Plan.Paths.cover
end Gruppen2048.Flat.V
