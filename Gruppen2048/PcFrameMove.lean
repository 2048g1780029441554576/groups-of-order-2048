module

public import Gruppen2048.PcFrameLabel
public import Gruppen2048.PcPairLinear
public import Gruppen2048.PcLineChange

/-!
# Züge auf Rahmen

Eine Substitution der Erzeuger, die jede Maske `encode bs x` in die Maske
`encode bs (U x)` überführt, bildet Rahmen auf Rahmen ab und erhält dabei die
beschriebene Gruppe. Die Relation `Step` hält eine einzelne solche Substitution
fest, die Eigenschaft `Keeps` nur noch ihre Wirkung auf Gruppen mit
vorgegebener Maskenbasis. Letztere ist unter Verkettung abgeschlossen.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Die Substitution `g` erhält Präsentationen von `rs` und wirkt auf den
Masken der Faktoren durch die injektive lineare Abbildung `U`. -/
def Step {d : ℕ} (rs : Code) (bs g : List ℕ) (U : Vec d →ₗ[F] Vec d) : Prop :=
  Function.Injective U ∧
  ∀ {H : Type} [Group H] {xs : List H}, Presents rs xs →
    Presents rs (Mark.substW xs g) ∧ ∀ x : Vec d,
      LineChange rs xs (Mark.substW xs g) (encode bs x) (encode bs (U x))

/-- Die injektive lineare Abbildung `U` erhält die durch einen Rahmen
beschriebenen Gruppen. -/
def Keeps {d : ℕ} (p : List ℕ) (rs : Code) (bs : List ℕ) (U : Vec d →ₗ[F] Vec d) : Prop :=
  Function.Injective U ∧
  ∀ {G : Type} [Group G] {q r : Frame d}, r.val = (U q.val.1,U q.val.2) →
    HasBasis p 2 G (rs,frameBits bs q) → HasBasis p 2 G (rs,frameBits bs r)

/-- Ein Zug überführt die Faktoren zu den Masken eines Rahmens in die
Faktoren zu den Masken des Bildrahmens. -/
theorem Step.lines {d : ℕ} {rs : Code} {bs g vs : List ℕ} {U : Vec d →ₗ[F] Vec d}
    (hs : Step rs bs g U) (hc : Chart d bs vs) {G H : Type} [Group G] [Group H]
    {φ : G →* H} {xs : List H} {q r : Frame d} (hp : Presents rs xs)
    (he : r.val = (U q.val.1,U q.val.2))
    (h : ∀ a ∈ (combos (frameBits bs q)).tail, HasLine φ rs xs a) :
    ∀ a ∈ (combos (frameBits bs r)).tail, HasLine φ rs (Mark.substW xs g) a := by
  intro a ha
  obtain ⟨y,hy,ey⟩ := hc.tail r ha
  rw [he] at hy
  -- Jeder Vektor der Bildebene hat ein Urbild in der alten Ebene.
  have key : ∃ x ∈ [q.val.1,q.val.2,q.val.1 + q.val.2], U x = y := by
    rcases mem_three_iff.mp hy with e | e | e
    · exact ⟨q.val.1,mem_three_iff.mpr (Or.inl rfl),e.symm⟩
    · exact ⟨q.val.2,mem_three_iff.mpr (Or.inr (Or.inl rfl)),e.symm⟩
    · exact ⟨q.val.1 + q.val.2,mem_three_iff.mpr (Or.inr (Or.inr rfl)),
        (map_add U q.val.1 q.val.2).trans e.symm⟩
  obtain ⟨x,hx,ex⟩ := key
  have hl : HasLine φ rs xs (encode bs x) := h _ ((tail_iff hc q x).mpr hx)
  have hch : LineChange rs xs (Mark.substW xs g) (encode bs x) (encode bs (U x)) :=
    (hs.2 hp).2 x
  have hr : HasLine φ rs (Mark.substW xs g) (encode bs (U x)) := hch hl
  rw [ex,ey] at hr
  exact hr

/-- Jeder Zug erhält die durch Rahmen beschriebenen Gruppen. -/
theorem Step.keeps {d : ℕ} {p : List ℕ} {rs : Code} {bs g vs : List ℕ} {U : Vec d →ₗ[F] Vec d}
    (hs : Step rs bs g U) (hc : Chart d bs vs) : Keeps p rs bs U := by
  refine ⟨hs.1,?_⟩
  intro G _ q r he hb
  obtain ⟨H,hH,hshape,φ,xs,hsurj,hker,hp,hl⟩ := hb
  have hp' : Presents rs xs := hp
  have hl' : ∀ a ∈ (combos (frameBits bs q)).tail, HasLine φ rs xs a := hl
  have hn : ∀ a ∈ (combos (frameBits bs r)).tail,
      HasLine φ rs (Mark.substW xs g) a := hs.lines hc hp' he hl'
  exact ⟨H,hH,hshape,φ,Mark.substW xs g,hsurj,hker,(hs.2 hp').1,hn⟩

/-- Die identische Abbildung erhält jede beschriebene Gruppe. -/
theorem Keeps.id {d : ℕ} (p : List ℕ) (rs : Code) (bs : List ℕ) :
    Keeps (d := d) p rs bs LinearMap.id := by
  refine ⟨fun _ _ h => h,?_⟩
  intro G _ q r he hb
  have e : r = q := Subtype.ext (he.trans (Prod.ext rfl rfl))
  rw [e]
  exact hb

/-- Die Eigenschaft ist unter Verkettung abgeschlossen: erst `V`, danach `U`. -/
theorem Keeps.comp {d : ℕ} {p : List ℕ} {rs : Code} {bs : List ℕ} {U V : Vec d →ₗ[F] Vec d}
    (hu : Keeps p rs bs U) (hv : Keeps p rs bs V) : Keeps p rs bs (U.comp V) := by
  have iu : Function.Injective U := hu.1
  have iv : Function.Injective V := hv.1
  refine ⟨?_,?_⟩
  · intro a b h
    have h' : U (V a) = U (V b) := h
    exact iv (iu h')
  · intro G _ q r he hb
    -- Der Zwischenrahmen ist das Bild von `q` unter `V`.
    have h1 : V q.val.1 ≠ 0 := fun h =>
      q.property.1 (iv (h.trans (map_zero V).symm))
    have h2 : V q.val.2 ≠ 0 := fun h =>
      q.property.2.1 (iv (h.trans (map_zero V).symm))
    have h3 : V q.val.1 ≠ V q.val.2 := fun h => q.property.2.2 (iv h)
    obtain ⟨m,em⟩ : ∃ m : Frame d, m.val = (V q.val.1,V q.val.2) :=
      ⟨⟨(V q.val.1,V q.val.2),h1,h2,h3⟩,rfl⟩
    have hm : HasBasis p 2 G (rs,frameBits bs m) := hv.2 em hb
    have er : r.val = (U m.val.1,U m.val.2) := by
      rw [em]
      exact he
    exact hu.2 er hm

end Gruppen2048.PC.Plane
