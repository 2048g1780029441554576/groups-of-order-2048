module

public import Gruppen2048.CubicExtension
public import Gruppen2048.CubicSplit

/-! Die Differenz zweier Faktorensysteme mit gleichem Bild und Rand
ist ein zentraler Kozykel. Bei gleicher Diagonale verschwindet sie
nach einem Wechsel der zentralen Koordinate. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {N : Type} [AddCommGroup N] {d e h : ℕ}

theorem difference (K : Layers N e h) (a b : Vec d → Vec d → N)
    (hp : ∀ x y, K.proj (a x y) = K.proj (b x y))
    (hl : ∀ x, a 0 x = b 0 x) (hr : ∀ x, a x 0 = b x 0)
    (ha : ∀ x y z, a x y + a (x+y) z - a x (y+z) - a y z =
      b x y + b (x+y) z - b x (y+z) - b y z) :
    ∃ c : Cochain d h, (∀ x y, K.inc (c x y) = a x y - b x y) ∧
      (∀ x, c 0 x = 0) ∧ (∀ x, c x 0 = 0) ∧
      ∀ x y z, c x y + c (x+y) z = c y z + c x (y+z) := by
  have hex : ∀ x y, ∃ z, K.inc z = a x y - b x y := by
    intro x y
    apply (K.exact _).mp
    rw [map_sub,hp,sub_self]
  choose c hc using hex
  refine ⟨c,hc,?_,?_,?_⟩
  · intro x
    apply K.inj
    rw [hc,hl,sub_self,map_zero]
  · intro x
    apply K.inj
    rw [hc,hr,sub_self,map_zero]
  · intro x y z
    apply K.inj
    rw [map_add,map_add,hc,hc,hc,hc,← sub_eq_zero]
    calc
      _ = (a x y + a (x+y) z - a x (y+z) - a y z) -
          (b x y + b (x+y) z - b x (y+z) - b y z) := by abel
      _ = 0 := sub_eq_zero.mpr (ha x y z)

theorem correct_diagonal (K : Layers N e h) (a b : Vec d → Vec d → N)
    (hp : ∀ x y, K.proj (a x y) = K.proj (b x y))
    (hl : ∀ x, a 0 x = b 0 x) (hr : ∀ x, a x 0 = b x 0)
    (ha : ∀ x y z, a x y + a (x+y) z - a x (y+z) - a y z =
      b x y + b (x+y) z - b x (y+z) - b y z)
    (hd : ∀ x, a x x = b x x) :
    ∃ l : Vec d → Vec h, l 0 = 0 ∧
      ∀ x y, a x y + K.inc (l (x+y)) = K.inc (l x) + K.inc (l y) + b x y := by
  obtain ⟨c,hc,h0,h1,h2⟩ := K.difference a b hp hl hr ha
  have h3 : ∀ x, c x x = 0 := by
    intro x
    apply K.inj
    rw [hc,hd,sub_self,map_zero]
  obtain ⟨l,hz,hs⟩ := split_diagonal c h0 h1 h2 h3
  refine ⟨l,hz,?_⟩
  intro x y
  rw [← map_add,← hs,map_add,hc]
  abel

end Gruppen2048.Binary.Third.Layers
