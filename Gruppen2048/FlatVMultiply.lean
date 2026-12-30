module
public import Gruppen2048.FlatVLists
public import Gruppen2048.FlatVQuicks
public import Gruppen2048.FlatVPairTable

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {p : Triple i.N}

def letter (x : Addr i) : Lift i := ⟨actionImg i x,baseSq i x⟩

theorem single (x : Addr i) :
    validFace i (actionImg i x) ∧ baseSq i x ∈ i.phi ∧ (letter x).OK :=
  (ledger_checked i).sound (((book_test i).1.2 x).1)

def solo (x : Addr i) := Lift.step (single x).2.2
def act (x : Addr i) := (solo x).α

theorem act_view (x : Addr i) : view (act x) = actionImg i x :=
  (single x).2.2.laws.hom_view

theorem act_eq {a : i.N →* i.N} {x : Addr i} (h : view a = actionImg i x) : a = act x := by
  have he := h.trans (act_view x).symm
  exact Images.determine (congrArg Images.B he) (congrArg Images.Z he) (congrArg Images.H he)

theorem act_normal (hi : Active i) (x : Addr i) : Mild (solo x) ∧ Normalized (act x) :=
  Quick.result (s:=solo x) (by change Quick (view (act x));rw [act_view];exact quick_test i hi x)
    (by change validFace i (view (act x));rw [act_view];exact (single x).1)

def entryNum (x y : Addr i) := cell i (pairTable i) x y
def changeBy (x y : Addr i) := switcher i (entryNum x y)
def entryTag (x y : Addr i) := dest (entryNum x y)
def occupied (x y : Addr i) := seed (ledger i) (entryTag x y) ≠ 0

def composeAt (x y : Addr i) : Addr i :=
  let n := (book i).which (entryTag x y)
  if hn : n < (book i).len then ⟨n,hn⟩ else x

theorem selected {x y : Addr i} (h : occupied x y) :
    (book i).tagAt (composeAt x y) = entryTag x y := by
  have hc := (book_test i).1.1 _ h
  simp only [composeAt,hc.1,↓reduceDIte]
  exact hc.2

theorem carries_exists (h : Valid p) {x : p.M} {a : i.N →* i.N}
    (c : Carries p x a) : ∃ s : Step i.N, s.α = a ∧ s.q ∈ i.phi := by
  have hu : series p.M 1 ≤ p.inc.range := by
    rw [h.first_eq]
    rintro _ ⟨k,_,rfl⟩
    exact ⟨k,rfl⟩
  obtain ⟨s,hs⟩ := stamp_of p.inc p.inj x (fun y => by
    rw [c,mul_inv_cancel_right]
    exact ⟨_,rfl⟩) (hu (Binary.sq_mem _))
  refine ⟨s,c.eq hs,h.one.mp ?_⟩
  rw [← hs.sq,← sq];exact Binary.sq_mem _

theorem must_fill (hp : Valid p) (e : Pairs i (pairTable i)) {x y : Addr i}
    {a b : p.M} (hx : Carries p a (act x)) (hy : Carries p b (act y)) : occupied x y := by
  intro hn
  obtain ⟨s,he,hq⟩ := carries_exists hp ((hx.prod hy).twist (changeBy x y))
  have hg : view s.α = face i (entryTag x y) := by
    rw [he];exact ((e x y).result (act_view x) (act_view y)).2
  have hv := ((e x y).2.2 hn).1
  have hh := ledger_checked i (entryTag x y)
  change seed (ledger i) (entryTag x y) = 0 at hn
  simp only [SeedTest,hn,↓reduceIte] at hh
  obtain ⟨n,hk⟩ := packed_eq _ hq
  apply hh hv n
  rw [hk,← hg]
  exact (one_iff _ (Images.view_law _) _).mpr (Lift.data_ok s)

theorem comp_eq (e : Pairs i (pairTable i)) {x y : Addr i} (h : occupied x y) :
    shifted ((act x).comp (act y)) (changeBy x y) = act (composeAt x y) := by
  apply act_eq
  rw [actionImg,selected h]
  exact ((e x y).result (act_view x) (act_view y)).2

theorem comp_phi (e : Pairs i (pairTable i)) (x y : Addr i) : changeBy x y ∈ i.phi :=
  (e x y).1

theorem comp_carry (e : Pairs i (pairTable i)) {x y : Addr i}
    {a b : p.M} (hx : Carries p a (act x)) (hy : Carries p b (act y)) (h : occupied x y) :
    Carries p (p.inc (changeBy x y)*(a*b)) (act (composeAt x y)) :=
  comp_eq e h ▸ (hx.prod hy).twist _

#print axioms Ordered.listed
#print axioms quick_test
end Gruppen2048.Flat.V
