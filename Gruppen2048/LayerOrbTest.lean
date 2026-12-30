module

public import Gruppen2048.LayerOrbPair
public import Gruppen2048.LayerTop

/-! Exakte Tests für einen festen Kandidaten P. Die übrigen Matrizen
sind durch die Ausgangsdaten festgelegt. Auch die Ablehnung eines
Kandidaten bedarf keiner Suche durch GL(e), GL(h) oder GL(k). -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Pairing

variable {d e h k : ℕ} {P : First d} {Q : End e} {p : End d}
  {A B : Datum d e h} {a b : Frame d e h k} {w : Inputs h} {v : Inputs k}

abbrev Test3 (A B : Datum d e h) (p : End d) (Q : End e) (w : Inputs h) :=
  (low A).Check (low B) p Q ((low B).induced p Q w)

abbrev Test4 (a b : Frame d e h k) (p : End d) (Q : End e) (w : Inputs h) (v : Inputs k) :=
  let Z := (low b.1).induced p Q w
  (high a).Check (high b) p Z ((high b).induced p Z v)

theorem test3 (hp : P.toLinearMap = p)
    (hq : ∀ x, Q (quad A.s x) = quad B.s (p x))
    (hw : (low A).Basis w) : LowerLink A B P ↔ Test3 A B p Q w := by
  subst p
  have hs := middleMatch_surjective A.s B.s P Q hq
  let R := LinearEquiv.ofBijective Q (Finite.injective_iff_bijective.mp
    (Finite.injective_iff_surjective.mpr hs))
  constructor
  · rintro ⟨R',Z,hg⟩
    obtain rfl : R' = R := middle_match_unique _ _ _ _ _ hg.quad_eq hq
    have hm : (low A).Maps (low B) P.toLinearMap Q Z.toLinearMap :=
      ⟨hg.square_eq,hg.action_eq⟩
    exact (Ops.maps_iff ..).mp (by rwa [← hm.forced hw])
  · intro ht
    have hm := (Ops.maps_iff ..).mpr ht
    exact ⟨R,LinearEquiv.ofBijective _ (hm.bijective P.surjective hs),hq,hm.1,hm.2⟩

theorem test4 (hp : P.toLinearMap = p)
    (hq : ∀ x, Q (quad a.1.s x) = quad b.1.s (p x))
    (hw : (low a.1).Basis w) (hv : (high a).Basis v) :
    Link a b P ↔ Test3 a.1 b.1 p Q w ∧ Test4 a b p Q w v := by
  subst p
  have hs := middleMatch_surjective a.1.s b.1.s P Q hq
  let R := LinearEquiv.ofBijective Q ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
  let Z := (low b.1).induced P.toLinearMap Q w
  constructor
  · rintro ⟨R',Z',U,hg,ht,hc⟩
    obtain rfl : R' = R := middle_match_unique _ _ _ _ _ hg.quad_eq hq
    have hm : (low a.1).Maps (low b.1) P.toLinearMap Q Z'.toLinearMap :=
      ⟨hg.square_eq,hg.action_eq⟩
    have hz : Z'.toLinearMap = Z := hm.forced hw
    have hu : (high a).Maps (high b) P.toLinearMap Z (lin U).toLinearMap := by
      rw [← hz]
      exact ⟨fun z => congrArg Multiplicative.toAdd (ht z),
        fun x z => congrArg Multiplicative.toAdd (hc x z)⟩
    refine ⟨(test3 rfl hq hw).mp ⟨_,_,hg⟩,?_⟩
    rw [hu.forced hv] at hu
    exact (Ops.maps_iff ..).mp hu
  · rintro ⟨h3,h4⟩
    have hm := (Ops.maps_iff ..).mpr h3
    have hz := hm.bijective P.surjective hs
    have hu := (Ops.maps_iff ..).mpr h4
    have hU := hu.bijective P.surjective hz.2
    exact ⟨R,LinearEquiv.ofBijective Z hz,mult (LinearEquiv.ofBijective _ hU),
      ⟨hq,hm.1,hm.2⟩,fun z => congrArg Multiplicative.ofAdd (hu.1 z),
      fun x z => congrArg Multiplicative.ofAdd (hu.2 x z)⟩

/-- Vorgegebene Spalten für Q werden an Punkten der quadratischen
Abbildung nachgerechnet. -/
theorem quad_test {s t : Family d e} (q r : Vec d → Vec e)
    (hq : ∀ x, quad s x = q x) (hr : ∀ x, quad t x = r x)
    (ht : ∀ (i : Fin (2^d)) j, Q (q (unpack d i.val)) j = r (p (unpack d i.val)) j) :
    ∀ x, Q (quad s x) = quad t (p x) := by
  intro x
  obtain ⟨i,rfl⟩ := (unpack_bijective d).surjective x
  rw [hq,hr]
  exact funext (ht i)

theorem bitMap_as_linear {ps : List ℕ} (h : Encodes P ps) :
    P.toLinearMap = bitMap d ps := LinearMap.ext fun x => (bitMap_eq h x).symm

#print axioms test3
#print axioms test4

end Gruppen2048.Binary.Fourth.Layer.Orb
