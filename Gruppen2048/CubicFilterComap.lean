module

public import Gruppen2048.CubicFilter
public import Mathlib.LinearAlgebra.Prod

/-! Die gefilterten Lösungsräume über dem Quotienten `V ⧸ I` werden als Urbild
eines Produktraums unter einer einzigen linearen Abbildung auf `V` beschrieben.

Vorausgesetzt wird, dass `CubicFilter` die Module mit `induced`, `comap_map`
und `common` transitiv öffentlich importiert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

open Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] {k r : ℕ}

/-- Verkettungsdefekt, Einschränkung längs `B` und Auswertung in `x`,
zusammengefasst zu einer linearen Abbildung. -/
noncomputable def raw (f : V →ₗ[F] V) (A : First k) (B : Vec r →ₗ[F] Vec k)
    (x : Vec k) :
    (Vec k →ₗ[F] V) →ₗ[F] ((Vec k →ₗ[F] V) × (Vec r →ₗ[F] V) × V) where
  toFun X := (f.comp X - X.comp A.toLinearMap, X.comp B, X x)
  map_add' X Z := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · refine LinearMap.ext fun v => ?_
      change f (X v + Z v) - (X (A v) + Z (A v)) =
        (f (X v) - X (A v)) + (f (Z v) - Z (A v))
      rw [map_add f, add_sub_add_comm]
    · exact LinearMap.ext fun _ => rfl
    · rfl
  map_smul' c X := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · refine LinearMap.ext fun v => ?_
      change f (c • X v) - c • X (A v) = c • (f (X v) - X (A v))
      rw [map_smul f, smul_sub]
    · exact LinearMap.ext fun _ => rfl
    · rfl

/-- Der zulässige Spielraum: Defekt und Einschränkung liegen in `I`,
die Auswertung liegt in `N`. -/
def slack (I N : Submodule F V) (k r : ℕ) :
    Submodule F ((Vec k →ₗ[F] V) × (Vec r →ₗ[F] V) × V) :=
  (component I k).prod ((component I r).prod N)

/-- Eine Abbildung liegt genau dann in `component I k`, wenn alle ihre Werte
in `I` liegen. -/
theorem mem_component_iff_forall (I : Submodule F V) (X : Vec k →ₗ[F] V) :
    X ∈ component I k ↔ ∀ v, X v ∈ I := by
  constructor
  · intro h v
    have hk : X ∈ LinearMap.ker (post I k) := h
    have h0 : post I k X = 0 := LinearMap.mem_ker.mp hk
    have hv : I.mkQ (X v) = 0 := LinearMap.congr_fun h0 v
    exact (mkQ_eq_zero I (X v)).mp hv
  · intro h
    have h0 : post I k X = 0 :=
      LinearMap.ext fun v => (mkQ_eq_zero I (X v)).mpr (h v)
    have hk : X ∈ LinearMap.ker (post I k) := LinearMap.mem_ker.mpr h0
    exact hk

/-- Punktweise Beschreibung des Urbilds von `slack` unter `raw`. -/
theorem mem_slack_comap_raw (f : V →ₗ[F] V) (I N : Submodule F V)
    (A : First k) (B : Vec r →ₗ[F] Vec k) (x : Vec k) (X : Vec k →ₗ[F] V) :
    X ∈ (slack I N k r).comap (raw f A B x) ↔
      (∀ v, f (X v) - X (A v) ∈ I) ∧ (∀ w, X (B w) ∈ I) ∧ X x ∈ N := by
  constructor
  · intro h
    have h' : raw f A B x X ∈ (component I k).prod ((component I r).prod N) :=
      Submodule.mem_comap.mp h
    obtain ⟨h1, h23⟩ := Submodule.mem_prod.mp h'
    obtain ⟨h2, h3⟩ := Submodule.mem_prod.mp h23
    have h1' : f.comp X - X.comp A.toLinearMap ∈ component I k := h1
    have h2' : X.comp B ∈ component I r := h2
    exact ⟨fun v => (mem_component_iff_forall I _).mp h1' v,
      fun w => (mem_component_iff_forall I _).mp h2' w, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : f.comp X - X.comp A.toLinearMap ∈ component I k :=
      (mem_component_iff_forall I _).mpr fun v => h1 v
    have h2' : X.comp B ∈ component I r :=
      (mem_component_iff_forall I _).mpr fun w => h2 w
    have h : raw f A B x X ∈ (component I k).prod ((component I r).prod N) :=
      Submodule.mem_prod.mpr ⟨h1', Submodule.mem_prod.mpr ⟨h2', h3⟩⟩
    exact Submodule.mem_comap.mpr h

/-- Punktweise Beschreibung des Urbilds des gefilterten Lösungsraums über dem
Quotienten unter der Nachschaltung der Quotientenabbildung. -/
theorem mem_filtered_comap_post (f : V →ₗ[F] V) (I N : Submodule F V)
    (hi : Stable f I) (hle : I ≤ N)
    (A : First k) (B : Vec r →ₗ[F] Vec k) (x : Vec k) (X : Vec k →ₗ[F] V) :
    X ∈ (filtered (common (induced f I hi) A (LinearMap.range B))
        (N.map I.mkQ) x).comap (post I k) ↔
      (∀ v, f (X v) - X (A v) ∈ I) ∧ (∀ w, X (B w) ∈ I) ∧ X x ∈ N := by
  constructor
  · intro h
    have h' : post I k X ∈ common (induced f I hi) A (LinearMap.range B) ⊓
        (N.map I.mkQ).comap (LinearMap.applyₗ (R := F) (M₂ := V ⧸ I) x) :=
      Submodule.mem_comap.mp h
    obtain ⟨hc, hn⟩ := Submodule.mem_inf.mp h'
    obtain ⟨he, hb⟩ := (mem_common _ _ _ _).mp hc
    refine ⟨fun v => ?_, fun w => ?_, ?_⟩
    · -- Die Verkettungsrelation im Quotienten bedeutet, dass der Defekt in `I` liegt.
      have e : I.mkQ (f (X v)) = I.mkQ (X (A v)) :=
        (induced_mk f I hi (X v)).symm.trans (he v)
      have h0 : I.mkQ (f (X v) - X (A v)) = 0 := by
        rw [map_sub, e, sub_self]
      exact (mkQ_eq_zero I (f (X v) - X (A v))).mp h0
    · have hw : B w ∈ LinearMap.range B := LinearMap.mem_range.mpr ⟨w, rfl⟩
      have hk : B w ∈ LinearMap.ker (post I k X) := hb hw
      have h0 : I.mkQ (X (B w)) = 0 := LinearMap.mem_ker.mp hk
      exact (mkQ_eq_zero I (X (B w))).mp h0
    · -- Wegen `I ≤ N` ist `N` das volle Urbild seines Bildes.
      have hs : X x ∈ (N.map I.mkQ).comap I.mkQ := hn
      rw [Interval.comap_map I N hle] at hs
      exact hs
  · rintro ⟨h1, h2, h3⟩
    have he : ∀ v, induced f I hi (post I k X v) = post I k X (A v) := by
      intro v
      have h0 : I.mkQ (f (X v) - X (A v)) = 0 :=
        (mkQ_eq_zero I (f (X v) - X (A v))).mpr (h1 v)
      rw [map_sub, sub_eq_zero] at h0
      exact (induced_mk f I hi (X v)).trans h0
    have hb : LinearMap.range B ≤ LinearMap.ker (post I k X) := by
      intro y hy
      obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hy
      have h0 : post I k X (B w) = 0 := (mkQ_eq_zero I (X (B w))).mpr (h2 w)
      exact LinearMap.mem_ker.mpr h0
    have hc : post I k X ∈ common (induced f I hi) A (LinearMap.range B) :=
      (mem_common _ _ _ _).mpr ⟨he, hb⟩
    have hm : I.mkQ (X x) ∈ N.map I.mkQ := Submodule.mem_map.mpr ⟨X x, h3, rfl⟩
    have hn : post I k X ∈
        (N.map I.mkQ).comap (LinearMap.applyₗ (R := F) (M₂ := V ⧸ I) x) := hm
    have h : post I k X ∈
        filtered (common (induced f I hi) A (LinearMap.range B)) (N.map I.mkQ) x :=
      Submodule.mem_inf.mpr ⟨hc, hn⟩
    exact Submodule.mem_comap.mpr h

/-- Das Urbild des Spielraums unter `raw` ist genau das Urbild des gefilterten
Lösungsraums über dem Quotienten `V ⧸ I`. -/
theorem raw_comap (f : V →ₗ[F] V) (I N : Submodule F V) (hi : Stable f I)
    (hle : I ≤ N) (A : First k) (B : Vec r →ₗ[F] Vec k) (x : Vec k) :
    (slack I N k r).comap (raw f A B x) =
      (filtered (common (induced f I hi) A (LinearMap.range B))
        (N.map I.mkQ) x).comap (post I k) :=
  Submodule.ext fun X =>
    (mem_slack_comap_raw f I N A B x X).trans
      (mem_filtered_comap_post f I N hi hle A B x X).symm

end Gruppen2048.Binary.Third.Pairing
