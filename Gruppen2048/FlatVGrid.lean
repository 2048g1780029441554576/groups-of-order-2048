module
public import Gruppen2048.FlatVGeos

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Geo

def band (g : Geo) (x y : ℕ) :=
  if x ≤ y ∧ g.Edge x y then
    let row := g.row x &&& g.row y &&& g.row (g.prod x y) &&& ((2^g.len-1) ^^^ (2^y-1))
    if g.marked.testBit x || g.marked.testBit y then row else row &&& g.marked
  else 0

theorem band_hit {g : Geo} {x y z : ℕ} (h : g.Sieve x y z) : (g.band x y).testBit z = true := by
  obtain ⟨_,_,hz,hxy,hyz,hm,hu,ha,hb,hc⟩ := h
  simp only [Edge] at ha hb hc
  rw [band,if_pos (And.intro hxy hu)]
  by_cases hh : (g.marked.testBit x || g.marked.testBit y) = true
  · simp [hh,ha,hb,hc,hz,not_lt.mpr hyz]
  have hv : g.marked.testBit z = true := by
    rcases hm with he|he|he
    · simp [he] at hh
    · simp [he] at hh
    exact he
  simp [hh,ha,hb,hc,hz,not_lt.mpr hyz,hv]

end Geo

structure Grid where
  size : ℕ
  keys : ℕ
  slots : ℕ

namespace Grid
variable (a : Grid)

def X (j : ℕ) := (a.keys >>> (18*j))%64
def Y (j : ℕ) := (a.keys >>> (18*j+6))%64
def Z (j : ℕ) := (a.keys >>> (18*j+12))%64

def part (x y j : ℕ) := if j < a.size ∧ a.X j = x ∧ a.Y j = y then 2^(a.Z j) else 0

def sectionMask (x y j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (sectionMask x y j n) ||| (a.part x y (j+n))

def row (g : Geo) (x y : ℕ) :=
  let v := a.slots >>> (16*(x*g.len+y))
  a.sectionMask x y (v%1024) ((v/1024)%64)

def ValidRange (g : Geo) (lo hi : ℕ) := ∀ x : Fin g.len, lo ≤ x.val → x.val < hi →
  ∀ y : Fin g.len, g.band x.val y.val = a.row g x.val y.val

instance (g : Geo) (lo hi : ℕ) : Decidable (a.ValidRange g lo hi) := by
  unfold ValidRange;infer_instance

abbrev Checked (g : Geo) := a.ValidRange g 0 g.len

variable {a}
theorem ValidRange.join {g : Geo} {lo mid hi} (h : a.ValidRange g lo mid)
    (u : a.ValidRange g mid hi) : a.ValidRange g lo hi := by
  intro x hx hx'
  by_cases hh : x.val < mid
  · exact h x hx hh
  exact u x (le_of_not_gt hh) hx'

theorem extract {x y z j n} (h : (a.sectionMask x y j n).testBit z = true) :
    ∃ k : Fin a.size, a.X k.val = x ∧ a.Y k.val = y ∧ a.Z k.val = z := by
  induction n with
  | zero => simp [sectionMask] at h
  | succ n ih =>
    rw [sectionMask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    unfold part at h
    split at h
    · next hu =>
      exact ⟨⟨j+n,hu.1⟩,hu.2.1,hu.2.2,of_decide_eq_true (by rwa [Nat.testBit_two_pow] at h)⟩
    simp at h

theorem cover {g : Geo} (h : a.Checked g) {x y z} (hs : g.Sieve x y z) :
    ∃ k : Fin a.size, a.X k.val = x ∧ a.Y k.val = y ∧ a.Z k.val = z := by
  have hh := Geo.band_hit hs
  rw [h ⟨x,hs.1⟩ (Nat.zero_le _) hs.1 ⟨y,hs.2.1⟩] at hh
  exact extract hh

end Grid
end Gruppen2048.Flat.V
