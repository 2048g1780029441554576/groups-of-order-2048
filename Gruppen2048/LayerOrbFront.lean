module

public import Gruppen2048.LayerOrbBlocks
public import Gruppen2048.CubicWideRepresent

/-! Bestimmung der aktiven Gruppe aus der quadratischen Abbildung
oder aus einer bereits bewiesenen Liste aktiver Wechsel. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Pairing Third.Wide Third.Wide.Diagonal

variable {r n : ℕ} {us : List Mat}

abbrev Accept (r t : ℕ) (u : Mat) :=
  ∃ k : Fin 6, ∀ x : Bits r, applyBits (Three.qcols k) ((t >>> (2*x.val)) % 4) =
    (t >>> (2*applyBits u x.val)) % 4

theorem front_quad {s : Family (r+n) 2} {p : Third.Wide.Diagonal.Factors r} {t : ℕ} {b c d e : Bits r}
    (h : Diagonal.Represents s (front r n) p) (ht : Diagonal.Table p t)
    (hu : ∀ u ∈ us, GoodMatrix r u)
    (hs : ∀ k, Samples t us.get (Three.qcols k) b c d e)
    (ha : ∀ u ∈ us, Accept r t u) :
    Front (r := r) (n := n) (Third.Wide.parent s) us := by
  intro P
  constructor
  · intro hp
    obtain ⟨i,hi⟩ := recognize h ht (fun i => enc (hu _ (us.get_mem i))) hs P hp
    exact ⟨_,us.get_mem i,hi⟩
  · rintro ⟨u,hm,he⟩
    obtain ⟨k,hk⟩ := ha u hm
    refine (middle_match_iff _ _ _).mpr ⟨Three.middle k,fun v => ?_⟩
    change ∀ x, front r n (P x) = mat r u (front r n x) at he
    obtain ⟨x,hx⟩ := (unpack_bijective r).surjective (front r n v)
    change unpack r x.val = _ at hx
    let y : Bits r := ⟨applyBits u x.val,applyBits_lt (enc (hu _ hm)).2.1 _⟩
    have hy : front r n (P v) = unpack r y := by
      rw [he,← hx,← (enc (hu _ hm)).apply]
    rw [quad,quad,h,h,hy,← hx,funext (ht x),funext (ht y),← (Three.encQ k).apply,hk]

theorem front_list {I : Type} {H : Subgroup (First (r+n))} {indices : List I}
    {a : I → First r} {cols : I → Mat} (ha : ∀ i, Encodes (a i) (cols i))
    (h : ∀ P, P ∈ H ↔ ∃ i ∈ indices, ∀ x, (Three.coords r n (P x)).1 =
      a i (Three.coords r n x).1)
    (he : us = indices.map cols) :
    Front (r := r) (n := n) H us := by
  intro P
  rw [h,he]
  have hh (i : I) : mat r (cols i) = a i := Third.Support.pick_eq (ha i)
  constructor
  · rintro ⟨i,hi,hu⟩
    exact ⟨_,List.mem_map_of_mem hi,by rw [hh]; exact hu⟩
  · rintro ⟨u,hm,hu⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    rw [hh] at hu
    exact ⟨i,hi,hu⟩

#print axioms front_quad
#print axioms front_list

end Gruppen2048.Binary.Fourth.Layer.Orb
