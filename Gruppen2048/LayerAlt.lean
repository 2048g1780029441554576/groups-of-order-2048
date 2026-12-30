module

public import Gruppen2048.LayerQuiet

/-! Die Kommutatorpaarung auf der abelschen mittleren Gruppe.
Freie Spalten löschen alle Paarungen von Erzeugern mit trivialer Projektion. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers

variable {G M : Type} [Group G] [AddCommGroup M] {d e h k : ℕ}

theorem difference_add {t : G → G → M} (hm : ∀ x y : G, x*y = y*x)
    (ht : ∀ x y z, diff t x y z = 0) (x y z : G) :
    t (x*y) z - t z (x*y) = (t x z - t z x) + (t y z - t z y) := by
  have ha := ht x y z
  have hb := ht z x y
  have hc := ht x z y
  rw [diff,sub_eq_zero,sub_eq_iff_eq_add] at ha hb hc
  rw [hm z x] at hb
  rw [hm z y] at hc
  rw [eq_sub_of_add_eq' ha,eq_sub_of_add_eq hb,eq_sub_of_add_eq hc]
  abel

variable {A : Datum d e h} {r : Next A k}

def genH (s : Family d e) (i : Fin d) : Twist s := (0,unit i)

namespace Start

variable (o : Start r) (x : Lower r)

noncomputable def clearPairs : Pair d → Vec k := fun p =>
  carrierFibre (o.cap x (genH A.s p.val.1) (genH A.s p.val.2) -
    o.cap x (genH A.s p.val.2) (genH A.s p.val.1))

theorem clear_lt (i j : Fin d) (ij : i < j)
    (he : (parent A (o.g+x.val.1)).factor (genH A.s i) (genH A.s j) =
      (parent A (o.g+x.val.1)).factor (genH A.s j) (genH A.s i)) :
    o.lifted x (o.clearPairs x) (genH A.s i) (genH A.s j) =
      o.lifted x (o.clearPairs x) (genH A.s j) (genH A.s i) := by
  let y := o.cap x (genH A.s i) (genH A.s j)
  let z := o.cap x (genH A.s j) (genH A.s i)
  have hz : carrierProj r.T (y-z) = 0 := by
    rw [map_sub,(o.cap_law x).proj,(o.cap_law x).proj,he,sub_self]
  obtain ⟨w,hw⟩ := (carrier_exact r.T _).mp hz
  change y + carrierInc r.T (bil (o.clearPairs x) (unit i) (unit j)) =
    z + carrierInc r.T (bil (o.clearPairs x) (unit j) (unit i))
  have hp : o.clearPairs x ⟨(i,j),ij.le⟩ = w := by
    change carrierFibre (y-z) = w
    rw [← hw]
    rfl
  rw [bil_unit_le _ i j ij.le,bil_unit_gt _ j i ij,hp,map_zero,add_zero]
  have hw' : y = carrierInc r.T w + z := sub_eq_iff_eq_add.mp hw.symm
  rw [hw',add_comm _ z,add_assoc,← map_add,twice,map_zero,add_zero]

theorem clear_eq (i j : Fin d)
    (he : (parent A (o.g+x.val.1)).factor (genH A.s i) (genH A.s j) =
      (parent A (o.g+x.val.1)).factor (genH A.s j) (genH A.s i)) :
    o.lifted x (o.clearPairs x) (genH A.s i) (genH A.s j) =
      o.lifted x (o.clearPairs x) (genH A.s j) (genH A.s i) := by
  rcases lt_trichotomy i j with h|h|h
  · exact o.clear_lt x _ _ h he
  · rw [h]
  · exact (o.clear_lt x _ _ h he.symm).symm

variable (p : Pair d → Vec k)

noncomputable def alt (u v : Twist A.s) :=
  o.lifted x p u v - o.lifted x p v u

variable (hm : ∀ u v : Twist A.s, u*v = v*u) (hc : r.C = 0)

include hm hc in
theorem alt_left (u v y : Twist A.s) :
    o.alt x p (u*v) y = o.alt x p u y + o.alt x p v y := by
  apply difference_add hm
  intro a b c
  rw [(o.lifted_law x p).law,hc]
  simp

include hm hc in
theorem alt_right (u v y : Twist A.s) :
    o.alt x p u (v*y) = o.alt x p u v + o.alt x p u y := by
  have he (a b) : o.alt x p a b = -o.alt x p b a := (neg_sub _ _).symm
  rw [he,o.alt_left x p hm hc,neg_add,← he,← he]

#print axioms clear_eq
#print axioms alt_right

end Start
end Gruppen2048.Binary.Fourth.Layer
