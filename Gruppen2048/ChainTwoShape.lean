module

public import Gruppen2048.ChainTwoSplit
public import Gruppen2048.FlatTower

/-! # Fall II ab drei Einsen: Achsen und Isomorphiekriterium

Jede Gruppe G vom Typ `Flat.Shape G d e h` (Schichten d, e und h+2 Einsen) ist durch Q = G/P_{h+2},
einen Charakter auf Q und einen skalaren Kozykel auf dessen Kern bestimmt. Zwei solche Gruppen sind genau dann
isomorph, wenn die Daten durch einen Isomorphismus der Quotienten und einen Korand verbunden sind. -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat

variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {m d e h : ℕ}

theorem Ends.fits (n : Ends G m) : ∃ (a : Base (G ⧸ series G m)) (b : a.Projection G),
    b.p = QuotientGroup.mk' (series G m) ∧ b.Fits m := by
  obtain ⟨a,b,hp,hz⟩ := n.axes
  have hk : b.p.ker = series G m := by rw [hp,QuotientGroup.ker_mk']
  refine ⟨a,b,hp,hk,hz,fun t ht => n.last.strict fun u hu => ?_⟩
  obtain ⟨i,j,rfl⟩ := b.cover u (show u ∈ b.p.ker by rw [hk]; exact hu)
  rcases scalar_cases i with rfl | rfl
  · exact hz j
  · have he : b.z 1 j = b.z 1 t * b.z 0 (t+j) := by
      rw [b.add,add_zero,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
    rw [he]
    exact mul_mem ht (hz _)

theorem ends_of_shape (s : Flat.Shape G d e h) : Ends G (h+2) where
  two := by omega
  skip := s.skip.later (by omega)
  last := layer_line s.size (by omega) (by omega)
  end' := layer_line s.size (by omega) (by omega)
  bot := s.size.series_eq_bot (by simp)

/-- Die Daten einer Gruppe: Charakter, Projektion, Kozykel und Schnitt. -/
structure Data (G : Type) [Group G] (m : ℕ) where
  a : Base (G ⧸ series G m)
  b : a.Projection G
  fits : b.Fits m
  j : (G ⧸ series G m) → (G ⧸ series G m) → F
  reads : Base.Reads b j

theorem Ends.data (n : Ends G m) : Nonempty (Data G m) := by
  obtain ⟨a,b,_,hf⟩ := n.fits
  obtain ⟨j,⟨r⟩⟩ := b.read
  exact ⟨⟨a,b,hf,j,r⟩⟩

/-- Das Isomorphiekriterium. -/
theorem Data.iso_iff (x : Data G m) (y : Data H m) :
    Nonempty (G ≃* H) ↔ Base.Related x.a y.a x.j y.j :=
  ⟨fun ⟨i⟩ => Base.related_of_iso x.reads y.reads x.fits y.fits i,fun h => h.iso x.reads y.reads⟩

noncomputable def shapeData (s : Flat.Shape G d e h) : Data G (h+2) := (ends_of_shape s).data.some

theorem shape_iso_iff (s : Flat.Shape G d e h) (t : Flat.Shape H d e h) :
    Nonempty (G ≃* H) ↔ Base.Related (shapeData s).a (shapeData t).a (shapeData s).j (shapeData t).j :=
  Data.iso_iff _ _

end Gruppen2048.Chain.Two
