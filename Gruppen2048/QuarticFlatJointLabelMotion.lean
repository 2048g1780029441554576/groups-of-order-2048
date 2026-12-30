module

public import Gruppen2048.QuarticFlatJointMotionPlane
public import Gruppen2048.QuarticFlatJointRollCols
public import Gruppen2048.QuarticFlatJointSolved

/-! Action of generators of the frame stabilizer on normalized mark codes. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

open Third.Pairing

variable {i : Fin d} {z : ℕ} {gs as : List ℕ}

variable {m : ℕ} {ps : Places} {f f' : Flags g r} {js js' : List ℕ}
    {J J' : Submodule F (Covec d)}

abbrev MovePair := List ℕ × List ℕ

def goodMotion (d r k c : ℕ) (gs js as : List ℕ) (u : MovePair) :=
  central d gs u.1 && holdsFactors d r c js u.1 && central k as u.2

def moveWord (d k c i : ℕ) (u : MovePair) := applyBits (rollCols d k c i u.1 u.2)

def labelWord {w : Vec d} (v : Canonical g C w K) (z : ℕ) :=
  z < 2^(k*(d+1)) ∧ markCodec d k v.val = unpack (k*(d+1)) z

theorem label_motion (hg : DualColumns g gs) (ha : Encodes (Code.dual K) as)
    (hj : Span (Code.coordinates d) (factorSpace f) js) (hw : f.val.1 (unit i) = 1)
    {u : MovePair} (hu : goodMotion d r k (covecCode f.val.1) gs js as u = true)
    (v : Canonical g f.val.1 (unit i) K) (hz : labelWord v z) :
    ∃ v' : Canonical g f.val.1 (unit i) K,
      labelWord v' (moveWord d k (covecCode f.val.1) i.val u z) ∧
      contribution g f.val.1 f.val.2 K v'.val = contribution g f.val.1 f.val.2 K v.val := by
  rw [goodMotion,Bool.and_eq_true,Bool.and_eq_true] at hu
  obtain ⟨P,hp,hpg⟩ := central_ok (encodes_dual hg) hu.1.1
  obtain ⟨B,hb,hbk⟩ := central_ok ha hu.2
  obtain ⟨hc,hx⟩ := holds_ok (dual_ok hp) hj hu.1.2
  let M' := roll f.val.1 (unit i) P B v.val
  have hh : Match P B f.val.1 v.val M' := roll_match hc _ _ _
  have hs : roll f.val.1 (unit i) g K M' = M' := by
    have hh' := (roll_iff hw f.property.2.1).mp v.property
    exact (roll_iff hw f.property.2.1).mpr ⟨trim_clean hw _,hh.stable hc f.property.2.1 hpg hbk hh'.2⟩
  have hr := roll_cols f.val.1 i (dual_ok hp) hb
  refine ⟨⟨M',hs⟩,⟨applyBits_lt hr.bound _,hr.apply hz.2⟩,?_⟩
  exact (Related.equal ⟨hh,hpg,hbk,hc,hx⟩).symm

theorem label_solved (hg : DualColumns g gs) (ha : Encodes (Code.dual K) as)
    {bs} (h : solved (k*(d+1)) (rollCols d k (covecCode C) i.val gs as) bs = true) :
    (generated bs).Nodup ∧ (generated bs).length = Nat.card (Canonical g C (unit i) K) ∧
      ∀ z, z ∈ generated bs ↔ ∃ v : Canonical g C (unit i) K, labelWord v z := by
  obtain ⟨hn,hs,he⟩ := solved_words (roll_cols C i hg ha) h
  refine ⟨hn,hs,fun z => ?_⟩
  rw [he]
  exact ⟨fun ⟨hz,M,hm,hu⟩ => ⟨⟨M,hm⟩,hz,hu⟩,
    fun ⟨v,hz,hu⟩ => ⟨hz,v.val,v.property,hu⟩⟩

end Gruppen2048.Binary.Fourth.Flat.Joint
