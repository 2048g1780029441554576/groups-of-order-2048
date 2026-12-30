module
public import Gruppen2048.FlatVQuickPilot

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index}

def compose (a b : Images i.N) : Images i.N := ⟨a.read b.B,a.read b.Z,a.read b.H⟩

theorem compose_view (a b : i.N →* i.N) :
    compose (view a) (view b) = view (a.comp b) := by
  simp only [compose,Images.eval];rfl

theorem after_view (a : i.N →* i.N) (k : i.N) : after (view a) k = view (shifted a k) := rfl

def switcher (i : Index) (c : ℕ) := fromNum i (c%256)
def dest (c : ℕ) := decodeTag (c/256)

def agrees (a b : Images i.N) := a.B = b.B ∧ a.Z = b.Z ∧ a.H = b.H

instance (a b : Images i.N) : Decidable (agrees a b) := by unfold agrees;infer_instance

theorem agrees.eq {a b : Images i.N} (h : agrees a b) : a = b := by
  cases a;cases b
  simp only [agrees] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

def CheckedPair (i : Index) (x y : Addr i) (c : ℕ) :=
  let k := switcher i c
  let t := dest c
  let a := actionImg i x
  let b := actionImg i y
  Index.odd k = false ∧ agrees (after (compose a b) k) (face i t) ∧
    (seed (ledger i) t = 0 → validFace i (face i t) ∧ Quick (face i t))

instance (i : Index) (x y : Addr i) (c : ℕ) : Decidable (CheckedPair i x y c) := by
  unfold CheckedPair;dsimp only;infer_instance

def cell (i : Index) (m : ℕ) (x y : Addr i) :=
  (m >>> (16*(x.val*(book i).len + y.val)))%65536

def PairsOn (i : Index) (m lo hi : ℕ) := ∀ x : Addr i, lo ≤ x.val → x.val < hi →
  ∀ y : Addr i, CheckedPair i x y (cell i m x y)

instance (i : Index) (m lo hi : ℕ) : Decidable (PairsOn i m lo hi) := by
  unfold PairsOn;infer_instance

def Pairs (i : Index) (m : ℕ) := ∀ x y : Addr i, CheckedPair i x y (cell i m x y)

theorem PairsOn.join {m lo mid hi} (h : PairsOn i m lo mid) (u : PairsOn i m mid hi) :
    PairsOn i m lo hi := by
  intro x hx hx'
  by_cases hh : x.val < mid
  · exact h x hx hh
  exact u x (le_of_not_gt hh) hx'

theorem PairsOn.finish {m} (h : PairsOn i m 0 (book i).len) : Pairs i m :=
  fun x => h x (Nat.zero_le _) x.isLt

theorem CheckedPair.result {x y : Addr i} {c : ℕ} (h : CheckedPair i x y c)
    {a b : i.N →* i.N} (ha : view a = actionImg i x) (hb : view b = actionImg i y) :
    switcher i c ∈ i.phi ∧ view (shifted (a.comp b) (switcher i c)) = face i (dest c) := by
  refine ⟨h.1,?_⟩
  rw [← after_view,← compose_view,ha,hb]
  exact h.2.1.eq
end Gruppen2048.Flat.V
