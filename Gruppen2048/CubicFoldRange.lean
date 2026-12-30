module

public import Gruppen2048.CubicFoldBase

/-! Das Bild der Abbildung `left` hängt nur vom Bild von `t` ab. Es stimmt mit
dem Raum `rawSpace` überein, bei dem `LinearMap.range t` als Spielraum dient. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {V U : Type} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
    {k : ℕ}

/-- Jede lineare Abbildung aus dem nulldimensionalen Raum ist null. -/
theorem hom_vec_zero (Y : Vec 0 →ₗ[F] V) : Y = 0 :=
  lift_hom_ext fun i => Fin.elim0 i

/-- Eine Abbildung mit Werten im Bild von `t` faktorisiert über `t`. -/
theorem exists_comp_eq (t : U →ₗ[F] V) (X : Vec k →ₗ[F] V)
    (h : ∀ v, X v ∈ LinearMap.range t) :
    ∃ a : Vec k →ₗ[F] U, t.comp a = X := by
  -- Urbilder werden auf den Einheitsvektoren gewählt.
  have hex : ∀ i : Fin k, ∃ u : U, t u = X (Pi.single i 1 : Fin k → F) :=
    fun i => LinearMap.mem_range.mp (h _)
  choose u hu using hex
  refine ⟨liftCombine u, lift_hom_ext fun i => ?_⟩
  change t (liftCombine u (Pi.single i 1 : Fin k → F)) = _
  rw [liftCombine_single]
  exact hu i

/-- Punktweise Beschreibung von `slack` im Fall `r = 0`: die mittlere
Komponente liefert keine Bedingung. -/
theorem mem_slack_zero_iff (I N : Submodule F V) (X : Vec k →ₗ[F] V)
    (Y : Vec 0 →ₗ[F] V) (n : V) :
    ((X, Y, n) : (Vec k →ₗ[F] V) × (Vec 0 →ₗ[F] V) × V) ∈ slack I N k 0 ↔
      (∀ v, X v ∈ I) ∧ n ∈ N := by
  constructor
  · intro h
    have h0 : ((X, Y, n) : (Vec k →ₗ[F] V) × (Vec 0 →ₗ[F] V) × V) ∈
        (component I k).prod ((component I 0).prod N) := h
    obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp h0
    obtain ⟨_, h3⟩ := Submodule.mem_prod.mp h2
    exact ⟨(mem_component_iff_forall I X).mp h1, h3⟩
  · rintro ⟨hX, hn⟩
    have hY : Y ∈ component I 0 := by
      rw [hom_vec_zero Y]
      exact (component I 0).zero_mem
    have h0 : ((X, Y, n) : (Vec k →ₗ[F] V) × (Vec 0 →ₗ[F] V) × V) ∈
        (component I k).prod ((component I 0).prod N) :=
      Submodule.mem_prod.mpr
        ⟨(mem_component_iff_forall I X).mpr hX, Submodule.mem_prod.mpr ⟨hY, hn⟩⟩
    exact h0

/-- Das Bild von `left` ist der Raum `rawSpace` zum Bild von `t`. -/
theorem left_range (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (t : U →ₗ[F] V) :
    LinearMap.range (left f N A x t) =
      rawSpace f (LinearMap.range t) N A (0 : Vec 0 →ₗ[F] Vec k) x := by
  apply le_antisymm
  · intro w hw
    obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hw
    change left f N A x t z ∈ slack (LinearMap.range t) N k 0 ⊔
      LinearMap.range (raw f A (0 : Vec 0 →ₗ[F] Vec k) x)
    refine Submodule.mem_sup.mpr
      ⟨(t.comp z.2.1, (0 : Vec 0 →ₗ[F] V), z.2.2.val), ?_,
        raw f A (0 : Vec 0 →ₗ[F] Vec k) x z.1,
        LinearMap.mem_range.mpr ⟨z.1, rfl⟩, ?_⟩
    · exact (mem_slack_zero_iff (LinearMap.range t) N (t.comp z.2.1) 0 z.2.2.val).mpr
        ⟨fun v => LinearMap.mem_range.mpr ⟨z.2.1 v, rfl⟩, z.2.2.property⟩
    · exact add_comm _ _
  · intro w hw
    have hw' : w ∈ slack (LinearMap.range t) N k 0 ⊔
        LinearMap.range (raw f A (0 : Vec 0 →ₗ[F] Vec k) x) := hw
    obtain ⟨s, hs, q, hq, hsq⟩ := Submodule.mem_sup.mp hw'
    obtain ⟨X, hX⟩ := LinearMap.mem_range.mp hq
    obtain ⟨Z, Y, n⟩ := s
    obtain ⟨hZ, hn⟩ := (mem_slack_zero_iff (LinearMap.range t) N Z Y n).mp hs
    -- Der Anteil mit Werten im Bild von `t` wird nach `U` geliftet.
    obtain ⟨a, ha⟩ := exists_comp_eq t Z hZ
    refine LinearMap.mem_range.mpr ⟨(X, a, ⟨n, hn⟩), ?_⟩
    change raw f A (0 : Vec 0 →ₗ[F] Vec k) x X +
      (t.comp a, (0 : Vec 0 →ₗ[F] V), n) = w
    rw [hX, ha, ← hsq, hom_vec_zero Y]
    exact add_comm _ _

/-- Haben `t` und `s` dasselbe Bild, so haben auch die zugehörigen
Abbildungen `left` dasselbe Bild. -/
theorem left_range_congr (f : V →ₗ[F] V) (N : Submodule F V) (A : First k)
    (x : Vec k) {t s : U →ₗ[F] V} (h : LinearMap.range t = LinearMap.range s) :
    LinearMap.range (left f N A x t) = LinearMap.range (left f N A x s) := by
  rw [left_range f N A x t, left_range f N A x s, h]

end Gruppen2048.Binary.Third.Pairing.Fold
