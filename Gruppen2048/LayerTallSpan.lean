module

public import Gruppen2048.LayerTallPages

/-! Jeder Rahmen liefert einen Summanden. Die Teilstücke können unabhängig
geprüft werden, selbst wenn ein Elternteil Hunderte von Rahmen besitzt. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Tall

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Big

variable {d m e h k i n t x y : ℕ} {ps : Places} {hp : GoodPlaces d m ps}

noncomputable def feeAt (p : Page hp e h k) (hs : Sound hp e p.keys) (i : ℕ) :=
  if hi : i < p.size then fee (p.frames hs ⟨i,hi⟩) else 0

def Span (p : Page hp e h k) (i n v : ℕ) :=
  ∀ hs, ∑ j : Fin n, feeAt p hs (i+j.val) = v

variable {p : Page hp e h k}

theorem Span.one (hi : i < p.size) (r : Frame d e h k)
    (hr : ∀ hs, p.frames hs ⟨i,hi⟩ = r)
    {xs : List Item} (hx : Rated r xs) (hl : p.cols[i]! = lines xs)
    (hn : numerator xs / denom xs = x) : Span p i 1 x := by
  intro hs
  rw [Fin.sum_univ_one, Fin.val_zero, Nat.add_zero, feeAt, dif_pos hi]
  apply cost ((p.lines hs).2 ⟨i,hi⟩) _ hl hn
  rw [hr hs]
  exact hx

theorem Span.join (h1 : Span p i n x) (h2 : Span p (i+n) t y) :
    Span p i (n+t) (x+y) := by
  intro hs
  rw [Fin.sum_univ_add]
  simp only [Fin.coe_castAdd,Fin.val_natAdd,← Nat.add_assoc,h1 hs,h2 hs]

theorem Span.priced (hs : Span p 0 n x) (he : p.size = n) : Priced p x := by
  subst n
  intro h
  have hh := hs h
  simp only [Nat.zero_add, feeAt, Fin.isLt, ↓reduceDIte, Fin.eta] at hh
  exact hh

#print axioms Span.one
#print axioms Span.join
#print axioms Span.priced
end Gruppen2048.Binary.Fourth.Layer.Tall
