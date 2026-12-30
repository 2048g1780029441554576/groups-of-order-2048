module

public import Gruppen2048.CubicInterval
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite

/-! Invariante Unterräume oberhalb von `I` entsprechen invarianten
Unterräumen des Quotienten `V ⧸ I`. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval


variable {V : Type} [AddCommGroup V] [Module F V]

/-- Die von `f` auf dem Quotienten nach einem stabilen Unterraum induzierte Abbildung. -/
noncomputable def induced (f : V →ₗ[F] V) (I : Submodule F V) (hi : Stable f I) :
    (V ⧸ I) →ₗ[F] (V ⧸ I) :=
  Submodule.mapQ I I f (by
    intro x hx
    exact Submodule.mem_comap.mpr (hi x hx))

/-- Wirkung der induzierten Abbildung auf Restklassen. -/
theorem induced_mk (f : V →ₗ[F] V) (I : Submodule F V) (hi : Stable f I) (x : V) :
    induced f I hi (I.mkQ x) = I.mkQ (f x) := by
  rfl

/-- Eine Restklasse verschwindet genau dann, wenn der Vertreter in `I` liegt. -/
theorem mkQ_eq_zero (I : Submodule F V) (x : V) : I.mkQ x = 0 ↔ x ∈ I := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- Jedes Urbild unter der Quotientenabbildung enthält `I`. -/
theorem le_comap (I : Submodule F V) (W : Submodule F (V ⧸ I)) :
    I ≤ W.comap I.mkQ := by
  intro x hx
  rw [Submodule.mem_comap, (mkQ_eq_zero I x).mpr hx]
  exact W.zero_mem

/-- Das Bild des Urbilds ist der ursprüngliche Unterraum. -/
theorem map_comap (I : Submodule F V) (W : Submodule F (V ⧸ I)) :
    (W.comap I.mkQ).map I.mkQ = W := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact Submodule.mem_comap.mp hx
  · intro hy
    obtain ⟨x, rfl⟩ := I.mkQ_surjective y
    exact Submodule.mem_map.mpr ⟨x, Submodule.mem_comap.mpr hy, rfl⟩

/-- Für `I ≤ E` ist das Urbild des Bildes wieder `E`. -/
theorem comap_map (I E : Submodule F V) (hE : I ≤ E) :
    (E.map I.mkQ).comap I.mkQ = E := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hx)
    have h0 : I.mkQ (x - z) = 0 := by
      rw [map_sub, hzx, sub_self]
    have hI : x - z ∈ I := (mkQ_eq_zero I (x - z)).mp h0
    have h1 : x - z + z ∈ E := E.add_mem (hE hI) hz
    rwa [sub_add_cancel] at h1
  · intro hx
    exact Submodule.mem_comap.mpr (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)

/-- Bilder stabiler Unterräume sind unter der induzierten Abbildung stabil. -/
theorem stable_map (f : V →ₗ[F] V) (I : Submodule F V) (hi : Stable f I)
    (E : Submodule F V) (hs : Stable f E) :
    Stable (induced f I hi) (E.map I.mkQ) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  rw [induced_mk]
  exact Submodule.mem_map.mpr ⟨f x, hs x hx, rfl⟩

/-- Urbilder stabiler Unterräume sind stabil. -/
theorem stable_comap (f : V →ₗ[F] V) (I : Submodule F V) (hi : Stable f I)
    (W : Submodule F (V ⧸ I)) (hs : Stable (induced f I hi) W) :
    Stable f (W.comap I.mkQ) := by
  intro x hx
  have h1 := hs (I.mkQ x) (Submodule.mem_comap.mp hx)
  rw [induced_mk] at h1
  exact Submodule.mem_comap.mpr h1

/-- Kern der auf `E` eingeschränkten Quotientenabbildung. -/
theorem mem_ker_iff (I E : Submodule F V) (x : E) :
    x ∈ LinearMap.ker (I.mkQ.comp E.subtype) ↔ (x : V) ∈ I := by
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  exact mkQ_eq_zero I x.1

/-- Für `I ≤ E` ist der Kern der eingeschränkten Quotientenabbildung isomorph zu `I`. -/
noncomputable def kerEquiv (I E : Submodule F V) (hE : I ≤ E) :
    LinearMap.ker (I.mkQ.comp E.subtype) ≃ₗ[F] I where
  toFun x := ⟨x.1.1, (mem_ker_iff I E x.1).mp x.2⟩
  invFun y := ⟨⟨y.1, hE y.2⟩, (mem_ker_iff I E ⟨y.1, hE y.2⟩).mpr y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Das Bild der eingeschränkten Quotientenabbildung ist das Bild von `E`. -/
theorem range_eq_map (I E : Submodule F V) :
    LinearMap.range (I.mkQ.comp E.subtype) = E.map I.mkQ := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    exact Submodule.mem_map.mpr ⟨x.1, x.2, rfl⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact LinearMap.mem_range.mpr ⟨⟨x, hx⟩, rfl⟩

/-- Dimensionsformel für das Bild eines Unterraums oberhalb von `I`. -/
theorem finrank_map_add [Module.Finite F V] (I E : Submodule F V) (hE : I ≤ E) :
    Module.finrank F (E.map I.mkQ) + Module.finrank F I = Module.finrank F E := by
  have hk : Module.finrank F (LinearMap.ker (I.mkQ.comp E.subtype)) =
      Module.finrank F I := (kerEquiv I E hE).finrank_eq
  have hn := LinearMap.finrank_range_add_finrank_ker (I.mkQ.comp E.subtype)
  rw [range_eq_map I E, hk] at hn
  exact hn

/-- Dimension des Bildes bei vorgegebener Dimension von `E`. -/
theorem finrank_map_eq [Module.Finite F V] (I E : Submodule F V) (hE : I ≤ E)
    {e : ℕ} (he : Module.finrank F E = e) :
    Module.finrank F (E.map I.mkQ) = e - Module.finrank F I := by
  have h1 := finrank_map_add I E hE
  omega

/-- Dimension des Urbilds bei vorgegebener Dimension im Quotienten. -/
theorem finrank_comap_eq [Module.Finite F V] (I : Submodule F V)
    (W : Submodule F (V ⧸ I)) {e : ℕ} (h : Module.finrank F I ≤ e)
    (hW : Module.finrank F W = e - Module.finrank F I) :
    Module.finrank F (W.comap I.mkQ) = e := by
  have h1 := finrank_map_add I (W.comap I.mkQ) (le_comap I W)
  rw [map_comap I W] at h1
  omega

/-- Korrespondenz zwischen stabilen Unterräumen oberhalb von `I` und
stabilen Unterräumen des Quotienten. -/
noncomputable def quotientEquiv [Module.Finite F V] (f : V →ₗ[F] V)
    (I : Submodule F V) (hi : Stable f I) (e : ℕ) (h : Module.finrank F I ≤ e) :
    Between f I ⊤ e ≃ Planes (induced f I hi) (e - Module.finrank F I) where
  toFun E := ⟨E.1.map I.mkQ, stable_map f I hi E.1 E.2.2.2.1,
    finrank_map_eq I E.1 E.2.1 E.2.2.2.2⟩
  invFun W := ⟨W.1.comap I.mkQ, le_comap I W.1, le_top,
    stable_comap f I hi W.1 W.2.1, finrank_comap_eq I W.1 h W.2.2⟩
  left_inv E := Subtype.ext (comap_map I E.1 E.2.1)
  right_inv W := Subtype.ext (map_comap I W.1)

/-- Die Anzahl stabiler Unterräume oberhalb von `I` wird im Quotienten gezählt. -/
theorem quotient_card [Module.Finite F V] (f : V →ₗ[F] V) (I : Submodule F V)
    (hi : Stable f I) (e : ℕ) (h : Module.finrank F I ≤ e) :
    Nat.card (Between f I ⊤ e) =
      Nat.card (Planes (induced f I hi) (e - Module.finrank F I)) :=
  Nat.card_congr (quotientEquiv f I hi e h)

/-- Unterhalb der Dimension von `I` gibt es keine Zwischenräume. -/
theorem between_card_eq_zero [Module.Finite F V] (f : V →ₗ[F] V)
    (I K : Submodule F V) (e : ℕ) (h : e < Module.finrank F I) :
    Nat.card (Between f I K e) = 0 := by
  have : IsEmpty (Between f I K e) := ⟨fun E => by
    have h1 := finrank_map_add I E.1 E.2.1
    have h2 := E.2.2.2.2
    omega⟩
  exact Nat.card_of_isEmpty

end Gruppen2048.Binary.Third.Interval
