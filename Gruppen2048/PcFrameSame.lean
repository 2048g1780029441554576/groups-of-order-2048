module

public import Gruppen2048.PcFrameMove
public import Gruppen2048.PcFrameBalance
public import Gruppen2048.PcBasisOrbit

/-!
# Rahmen derselben Gruppe sind ausgeglichen

Jeder Zug der markierten Elterngruppe wirke linear auf den Rahmen, und diese
Wirkung permutiere eine Familie `A` linearer Abbildungen. Beschreiben dann zwei
Rahmen dieselbe Gruppe, so sind sie bezüglich `A` ausgeglichen. Damit trennt
jede Invariante, die nur von der Familie der umorientierten Bilder abhängt,
die Isomorphieklassen der letzten Schicht.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Jeder Zug aus `gs` wirkt durch eine injektive lineare Abbildung auf die
Vektoren, und die Komposition mit ihr permutiert die Familie `A`. -/
def CompleteSteps {d : ℕ} {I : Type} (rs : Code) (bs : List ℕ) (gs : Mark.Moves)
    (A : I → Vec d →ₗ[F] Vec d) : Prop :=
  ∀ g ∈ gs, ∃ U : Vec d →ₗ[F] Vec d, Step rs bs g U ∧
    ∃ σ : Equiv.Perm I, ∀ i, (A i).comp U = A (σ i)

/-- Liegen alle nichtleeren Teilsummen von `s` unter denen von `r`, so
unterscheiden sich beide Rahmen nur um eine Umorientierung und sind daher
bezüglich jeder Familie ausgeglichen. -/
theorem Chart.balanced_of_subset {d : ℕ} {I : Type} {bs vs : List ℕ}
    (hc : Chart d bs vs) (A : I → Vec d →ₗ[F] Vec d) {r s : Frame d}
    (h : ∀ a ∈ (combos (frameBits bs s)).tail, a ∈ (combos (frameBits bs r)).tail) :
    Balanced A r s := by
  -- Die Inklusion der Masken überträgt sich auf die Vektoren der Ebenen.
  have hmem : ∀ x : Vec d, x ∈ [s.val.1,s.val.2,s.val.1 + s.val.2] →
      x ∈ [r.val.1,r.val.2,r.val.1 + r.val.2] := fun x hx =>
    (tail_iff hc r x).mp (h (encode bs x) ((tail_iff hc s x).mpr hx))
  obtain ⟨j,hj⟩ := orient_of_mem r s
    (hmem s.val.1 (mem_three_iff.mpr (Or.inl rfl)))
    (hmem s.val.2 (mem_three_iff.mpr (Or.inr (Or.inl rfl))))
  exact balanced_orient A hj

/-- Entlang erreichbarer Präsentationen lässt sich ein Rahmen mitführen:
Der neue Rahmen ist zum alten ausgeglichen, und seine Teilsummen beschreiben
Faktoren bezüglich der neuen Präsentation. -/
theorem CompleteSteps.propagate {d : ℕ} {I : Type} {rs : Code} {bs vs : List ℕ}
    {gs : Mark.Moves} {A : I → Vec d →ₗ[F] Vec d}
    (hs : CompleteSteps rs bs gs A) (hc : Chart d bs vs)
    {G H : Type} [Group G] [Group H] {φ : G →* H} {xs ys : List H} {q : Frame d}
    (hy : Mark.Reach gs xs ys) (hp : Presents rs xs)
    (hl : ∀ a ∈ (combos (frameBits bs q)).tail, HasLine φ rs xs a) :
    ∃ s : Frame d, Balanced A q s ∧ Presents rs ys ∧
      ∀ a ∈ (combos (frameBits bs s)).tail, HasLine φ rs ys a := by
  induction hy with
  | refl => exact ⟨q,Balanced.refl A q,hp,hl⟩
  | @step zs g _ hg ih =>
    obtain ⟨s,hb,hz,hline⟩ := ih
    obtain ⟨U,hU,hσ⟩ := hs g hg
    have hinj : Function.Injective U := hU.1
    have h0 : ∀ x : Vec d, x ≠ 0 → U x ≠ 0 := fun x hx e =>
      hx (hinj (e.trans (map_zero U).symm))
    -- Das Bild des Rahmens unter `U` ist wieder ein Rahmen.
    obtain ⟨r,hr⟩ : ∃ r : Frame d, r.val = (U s.val.1,U s.val.2) :=
      ⟨⟨(U s.val.1,U s.val.2),h0 s.val.1 s.property.1,h0 s.val.2 s.property.2.1,
        fun e => s.property.2.2 (hinj e)⟩,rfl⟩
    exact ⟨r,hb.trans (balanced_step A U hr hσ),(hU.2 hz).1,
      hU.lines hc hz hr hline⟩

/-- Zwei Rahmen, die dieselbe Gruppe beschreiben, sind ausgeglichen. -/
theorem CompleteSteps.same {d : ℕ} {I : Type} {rs : Code} {bs p : List ℕ} {gs : Mark.Moves}
    {A : I → Vec d →ₗ[F] Vec d} {t : Code → ℕ → Bool}
    (hs : CompleteSteps rs bs gs A) (hc : Chart d bs (viable rs t))
    (hm : Mark.Marked p rs gs) (hr : Ready p t rs) (hpos : 0 < p.length)
    {G : Type} [Group G] [Finite G] {q r : Frame d} (hg : HasShape G (p ++ [2]))
    (hq : HasBasis p 2 G (rs,frameBits bs q)) (hr' : HasBasis p 2 G (rs,frameBits bs r)) :
    Balanced A q r := by
  obtain ⟨H,_,hh,xs,hp⟩ := hm.sound
  -- Beide Rahmen liefern eine Projektion auf dieselbe markierte Elterngruppe.
  obtain ⟨φ,hφ,hkφ,hb⟩ := hq.factors hp hh hpos hr hg (hc.good q)
  obtain ⟨χ,hχ,hkχ,hd⟩ := hr'.factors hp hh hpos hr hg (hc.good r)
  -- Die Projektionen unterscheiden sich nur um einen Wechsel der Präsentation.
  obtain ⟨ys,hy,he⟩ := (hg.layer_unmarked_iff hg hh hpos χ hχ hkχ φ hφ hkφ hp hr).mp
    ⟨MulEquiv.refl G⟩
  have hstart : ∀ a ∈ (combos (frameBits bs q)).tail, HasLine φ rs xs a := by
    intro a ha
    have hv := (hc.good q).admissible ha
    exact (hb a hv.1 hv.2).mpr ha
  -- Der Rahmen `q` wird entlang der Züge zu einem Rahmen `s` mitgeführt.
  obtain ⟨s,hbal,_,hl⟩ := hs.propagate hc (hm.full hp hy) hp hstart
  -- Alle Teilsummen von `s` sind Teilsummen von `r`.
  have hsub : ∀ a ∈ (combos (frameBits bs s)).tail,
      a ∈ (combos (frameBits bs r)).tail := by
    intro a ha
    have hv := (hc.good s).admissible ha
    exact (hd a hv.1 hv.2).mp ((he a hv.1 hv.2).mpr (hl a ha))
  exact hbal.trans (hc.balanced_of_subset A hsub).symm

end Gruppen2048.PC.Plane
