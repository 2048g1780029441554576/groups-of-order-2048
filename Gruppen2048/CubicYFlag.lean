module

public import Gruppen2048.CubicScalar
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-! Symmetrische Abbildungen Y in den Dualraum über dem Körper mit zwei
Elementen. Die Diagonale m ↦ Y m m ist linear und wird durch einen Vektor b
dargestellt. Damit werden alle Unterräume L von V × F klassifiziert, auf
denen Y u m = t * Y m m für alle (u,t) in L und alle m gilt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

namespace Flag

variable {V : Type} [AddCommGroup V] [Module F V]

/-! ### Die Diagonale -/

/-- In Charakteristik zwei ist jedes Element zu sich selbst invers. -/
theorem f_add_self (x : F) : x + x = 0 := by
  rcases scalar_cases x with hx | hx
  · rw [hx]
    decide
  · rw [hx]
    decide

/-- Die Diagonale einer symmetrischen Abbildung ist additiv. -/
theorem diag_add (Y : V →ₗ[F] Module.Dual F V) (h : ∀ u v, Y u v = Y v u)
    (u v : V) : Y (u + v) (u + v) = Y u u + Y v v := by
  -- Die gemischten Terme heben sich auf.
  have h2 : Y u v + Y v u = 0 := by
    rw [h v u]
    exact f_add_self _
  have h3 : Y (u + v) (u + v) = (Y u u + Y v v) + (Y u v + Y v u) := by
    simp only [map_add, LinearMap.add_apply]
    ring
  rw [h3, h2, add_zero]

/-- Die Diagonale ist mit Skalaren verträglich, da c * c = c gilt. -/
theorem diag_smul (Y : V →ₗ[F] Module.Dual F V) (c : F) (u : V) :
    Y (c • u) (c • u) = c • Y u u := by
  rcases scalar_cases c with hc | hc
  · subst hc
    simp only [zero_smul, map_zero]
  · subst hc
    simp only [one_smul]

/-- Die Diagonale als lineares Funktional. -/
noncomputable def diag (Y : V →ₗ[F] Module.Dual F V)
    (h : ∀ u v, Y u v = Y v u) : V →ₗ[F] F where
  toFun m := Y m m
  map_add' := diag_add Y h
  map_smul' := diag_smul Y

/-- Die Diagonale einer symmetrischen Abbildung liegt in deren Bild: Es gibt
einen Vektor b mit Y b m = Y m m für alle m. -/
theorem exists_diag [Module.Finite F V] (Y : V →ₗ[F] Module.Dual F V)
    (h : ∀ u v, Y u v = Y v u) : ∃ b : V, ∀ m, Y b m = Y m m := by
  by_cases hs : (diag Y h : Module.Dual F V) ∈ LinearMap.range Y
  · obtain ⟨b, hb⟩ := hs
    exact ⟨b, fun m => LinearMap.congr_fun hb m⟩
  · exfalso
    -- Trennendes Funktional auf dem Dualraum.
    obtain ⟨f, hfS, hf⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem hs inferInstance
    -- Es ist die Auswertung an einem Vektor w.
    obtain ⟨w, hw⟩ := (Module.evalEquiv F V).surjective f
    have hev : ∀ l : Module.Dual F V, f l = l w := by
      intro l
      rw [← hw]
      rfl
    have hm : f (Y w) ∈ (⊥ : Submodule F F) :=
      hf.le (Submodule.mem_map_of_mem (LinearMap.mem_range_self Y w))
    have h0 : f (Y w) = 0 := (Submodule.mem_bot F).mp hm
    -- Also verschwindet auch die Diagonale an der Stelle w.
    have h1 : Y w w = 0 := (hev (Y w)).symm.trans h0
    exact hfS ((hev (diag Y h)).trans h1)

/-- Elemente des Kerns liefern das Nullfunktional. -/
theorem ker_apply (Y : V →ₗ[F] Module.Dual F V) {r : V}
    (hr : r ∈ LinearMap.ker Y) (m : V) : Y r m = 0 :=
  LinearMap.congr_fun (LinearMap.mem_ker.mp hr) m

/-! ### Schnitt, flache und schiefe Unterräume -/

/-- Der Schnitt U = {u | (u,0) ∈ L} als Unterraum. -/
noncomputable def slice (L : Submodule F (V × F)) : Submodule F V :=
  L.comap (LinearMap.inl F V F)

theorem mem_slice (L : Submodule F (V × F)) (u : V) :
    u ∈ slice L ↔ (u, (0 : F)) ∈ L := Iff.rfl

/-- Der flache Unterraum U × {0}. -/
noncomputable def flat (U : Submodule F V) : Submodule F (V × F) :=
  U.comap (LinearMap.fst F V F) ⊓ LinearMap.ker (LinearMap.snd F V F)

theorem mem_flat (U : Submodule F V) (u : V) (t : F) :
    (u, t) ∈ flat U ↔ u ∈ U ∧ t = 0 := by
  unfold flat
  constructor
  · intro hp
    have hq := Submodule.mem_inf.mp hp
    exact ⟨hq.1, LinearMap.mem_ker.mp hq.2⟩
  · intro hp
    exact Submodule.mem_inf.mpr ⟨hp.1, LinearMap.mem_ker.mpr hp.2⟩

/-- Der schiefe Unterraum aller (u,t) mit u - t • c ∈ U. -/
noncomputable def skew (U : Submodule F V) (c : V) : Submodule F (V × F) :=
  U.comap (LinearMap.fst F V F - (LinearMap.snd F V F).smulRight c)

theorem mem_skew (U : Submodule F V) (c u : V) (t : F) :
    (u, t) ∈ skew U c ↔ u - t • c ∈ U := Iff.rfl

/-- Der Vektor (c,1) liegt im zugehörigen schiefen Unterraum. -/
theorem one_mem_skew (U : Submodule F V) (c : V) :
    (c, (1 : F)) ∈ skew U c := by
  have h1 : c - (1 : F) • c ∈ U := by
    rw [one_smul, sub_self]
    exact U.zero_mem
  exact h1

/-- Der Schnitt eines flachen Unterraums ist U. -/
theorem slice_flat (U : Submodule F V) : slice (flat U) = U := by
  refine Submodule.ext fun u => ?_
  constructor
  · intro hu
    exact ((mem_flat U u 0).mp hu).1
  · intro hu
    exact (mem_flat U u 0).mpr ⟨hu, rfl⟩

/-- Der Schnitt eines schiefen Unterraums ist U. -/
theorem slice_skew (U : Submodule F V) (c : V) : slice (skew U c) = U := by
  refine Submodule.ext fun u => ?_
  have e : u - (0 : F) • c = u := by
    rw [zero_smul, sub_zero]
  constructor
  · intro hu
    have h1 : u - (0 : F) • c ∈ U := hu
    rwa [e] at h1
  · intro hu
    have h1 : u - (0 : F) • c ∈ U := by
      rwa [e]
    exact h1

/-- Zwei schiefe Unterräume über demselben U stimmen genau dann überein,
wenn sich die Vektoren nur um ein Element von U unterscheiden. -/
theorem skew_eq_iff (U : Submodule F V) (c c' : V) :
    skew U c = skew U c' ↔ c - c' ∈ U := by
  constructor
  · intro he
    have h1 : c - (1 : F) • c' ∈ U := he.le (one_mem_skew U c)
    rwa [one_smul] at h1
  · intro h
    refine Submodule.ext ?_
    rintro ⟨u, t⟩
    have e : u - t • c' = (u - t • c) + t • (c - c') := by
      rw [smul_sub]
      abel
    constructor
    · intro hu
      have h1 : u - t • c ∈ U := hu
      have h2 : u - t • c' ∈ U := by
        rw [e]
        exact U.add_mem h1 (U.smul_mem t h)
      exact h2
    · intro hu
      have h1 : u - t • c' ∈ U := hu
      rw [e] at h1
      have h2 := U.sub_mem h1 (U.smul_mem t h)
      rw [add_sub_cancel_right] at h2
      exact h2

/-- Flache und schiefe Unterräume sind stets verschieden. -/
theorem flat_ne_skew (U U' : Submodule F V) (c : V) : flat U ≠ skew U' c := by
  intro he
  have h1 : (c, (1 : F)) ∈ flat U := he.symm.le (one_mem_skew U' c)
  have h2 : (1 : F) = 0 := ((mem_flat U c 1).mp h1).2
  exact absurd h2 (by decide)

/-- Enthält L einen Vektor (c,1), so ist L durch c und den Schnitt
vollständig bestimmt. -/
theorem mem_iff_sub (L : Submodule F (V × F)) {c : V}
    (hc : (c, (1 : F)) ∈ L) (u : V) (t : F) :
    (u, t) ∈ L ↔ u - t • c ∈ slice L := by
  have e : (u, t) - t • (c, (1 : F)) = (u - t • c, (0 : F)) := by
    refine Prod.ext rfl ?_
    change t - t • (1 : F) = 0
    rw [smul_eq_mul, mul_one, sub_self]
  constructor
  · intro hu
    have h1 := L.sub_mem hu (L.smul_mem t hc)
    rw [e] at h1
    exact h1
  · intro hu
    have h1 : (u - t • c, (0 : F)) ∈ L := hu
    rw [← e] at h1
    have h2 := L.add_mem h1 (L.smul_mem t hc)
    rw [sub_add_cancel] at h2
    exact h2

/-! ### Klassifikation -/

/-- Der Schnitt eines zulässigen Unterraums liegt im Kern von Y. -/
theorem slice_le_ker (Y : V →ₗ[F] Module.Dual F V) (L : Submodule F (V × F))
    (hL : ∀ p ∈ L, ∀ m, Y p.1 m = p.2 * Y m m) :
    slice L ≤ LinearMap.ker Y := by
  intro u hu
  refine LinearMap.mem_ker.mpr (LinearMap.ext fun m => ?_)
  have h1 : Y u m = 0 * Y m m := hL (u, 0) ((mem_slice L u).mp hu) m
  have h2 : Y u m = 0 := h1.trans (zero_mul _)
  exact h2

/-- Ein zulässiger Unterraum ist entweder flach oder schief, wobei der
schiefe Fall durch b + r mit einem r aus dem Kern von Y gegeben ist. -/
theorem flag_cases (Y : V →ₗ[F] Module.Dual F V) (L : Submodule F (V × F))
    (hL : ∀ p ∈ L, ∀ m, Y p.1 m = p.2 * Y m m)
    {b : V} (hb : ∀ m, Y b m = Y m m) :
    L = flat (slice L) ∨
      ∃ r ∈ LinearMap.ker Y, ∀ (u : V) (t : F),
        (u, t) ∈ L ↔ u - t • (b + r) ∈ slice L := by
  by_cases hex : ∃ c : V, (c, (1 : F)) ∈ L
  · -- Schiefer Fall mit r = c - b.
    right
    obtain ⟨c, hc⟩ := hex
    have hr : c - b ∈ LinearMap.ker Y := by
      refine LinearMap.mem_ker.mpr (LinearMap.ext fun m => ?_)
      have h1 : Y c m = 1 * Y m m := hL (c, 1) hc m
      have h2 : Y (c - b) m = 0 := by
        rw [map_sub, LinearMap.sub_apply, h1, hb m, one_mul, sub_self]
      exact h2
    have e : b + (c - b) = c := by
      abel
    refine ⟨c - b, hr, fun u t => ?_⟩
    rw [e]
    exact mem_iff_sub L hc u t
  · -- Flacher Fall: Die zweite Komponente ist immer null.
    left
    refine Submodule.ext ?_
    rintro ⟨u, t⟩
    constructor
    · intro hp
      rcases scalar_cases t with ht | ht
      · subst ht
        exact (mem_flat (slice L) u 0).mpr ⟨hp, rfl⟩
      · subst ht
        exact (hex ⟨u, hp⟩).elim
    · intro hp
      obtain ⟨hu, ht⟩ := (mem_flat (slice L) u t).mp hp
      subst ht
      exact hu

/-- Umkehrung im flachen Fall. -/
theorem flat_flag (Y : V →ₗ[F] Module.Dual F V) {U : Submodule F V}
    (hU : U ≤ LinearMap.ker Y) :
    ∀ p ∈ flat U, ∀ m, Y p.1 m = p.2 * Y m m := by
  rintro ⟨u, t⟩ hp m
  obtain ⟨hu, ht⟩ := (mem_flat U u t).mp hp
  have h1 : Y u m = 0 := ker_apply Y (hU hu) m
  change Y u m = t * Y m m
  rw [h1, ht, zero_mul]

/-- Umkehrung im schiefen Fall. -/
theorem skew_flag (Y : V →ₗ[F] Module.Dual F V) {U : Submodule F V}
    (hU : U ≤ LinearMap.ker Y) {b r : V} (hb : ∀ m, Y b m = Y m m)
    (hr : r ∈ LinearMap.ker Y) :
    ∀ p ∈ skew U (b + r), ∀ m, Y p.1 m = p.2 * Y m m := by
  rintro ⟨u, t⟩ hp m
  have hq : u - t • (b + r) ∈ U := hp
  have h1 : Y (u - t • (b + r)) m = 0 := ker_apply Y (hU hq) m
  have h2 : Y (u - t • (b + r)) m = Y u m - t * (Y b m + Y r m) := by
    simp only [map_sub, map_smul, map_add, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
  rw [h2, hb m, ker_apply Y hr m, add_zero] at h1
  change Y u m = t * Y m m
  exact sub_eq_zero.mp h1

/-- Vollständige Charakterisierung der zulässigen Unterräume durch ihren
Schnitt. -/
theorem flag_iff (Y : V →ₗ[F] Module.Dual F V) (L : Submodule F (V × F))
    {b : V} (hb : ∀ m, Y b m = Y m m) :
    (∀ p ∈ L, ∀ m, Y p.1 m = p.2 * Y m m) ↔
      slice L ≤ LinearMap.ker Y ∧
        (L = flat (slice L) ∨
          ∃ r ∈ LinearMap.ker Y, ∀ (u : V) (t : F),
            (u, t) ∈ L ↔ u - t • (b + r) ∈ slice L) := by
  constructor
  · intro hL
    exact ⟨slice_le_ker Y L hL, flag_cases Y L hL hb⟩
  · rintro ⟨hU, hflat | ⟨r, hr, hs⟩⟩
    · intro p hp m
      exact flat_flag Y hU p (hflat.le hp) m
    · rintro ⟨u, t⟩ hp m
      have hq : (u, t) ∈ skew (slice L) (b + r) :=
        (mem_skew (slice L) (b + r) u t).mpr ((hs u t).mp hp)
      exact skew_flag Y hU hb hr (u, t) hq m

/-- Parametrisierung der zulässigen Unterräume: Sie sind genau die flachen
und die schiefen Unterräume zu einem U im Kern von Y. -/
theorem flag_iff_exists (Y : V →ₗ[F] Module.Dual F V)
    (L : Submodule F (V × F)) {b : V} (hb : ∀ m, Y b m = Y m m) :
    (∀ p ∈ L, ∀ m, Y p.1 m = p.2 * Y m m) ↔
      ∃ U : Submodule F V, U ≤ LinearMap.ker Y ∧
        (L = flat U ∨ ∃ r ∈ LinearMap.ker Y, L = skew U (b + r)) := by
  constructor
  · intro hL
    refine ⟨slice L, slice_le_ker Y L hL, ?_⟩
    rcases flag_cases Y L hL hb with hflat | ⟨r, hr, hs⟩
    · exact Or.inl hflat
    · refine Or.inr ⟨r, hr, Submodule.ext ?_⟩
      rintro ⟨u, t⟩
      exact (hs u t).trans (mem_skew (slice L) (b + r) u t).symm
  · rintro ⟨U, hU, hflat | ⟨r, hr, hskew⟩⟩
    · intro p hp m
      exact flat_flag Y hU p (hflat.le hp) m
    · intro p hp m
      exact skew_flag Y hU hb hr p (hskew.le hp) m

/-- Zusammenfassung: Für symmetrisches Y existiert ein Vektor b, der die
Diagonale darstellt und alle zulässigen Unterräume parametrisiert. -/
theorem exists_flag_classification [Module.Finite F V]
    (Y : V →ₗ[F] Module.Dual F V) (h : ∀ u v, Y u v = Y v u) :
    ∃ b : V, (∀ m, Y b m = Y m m) ∧
      ∀ L : Submodule F (V × F),
        (∀ p ∈ L, ∀ m, Y p.1 m = p.2 * Y m m) ↔
          ∃ U : Submodule F V, U ≤ LinearMap.ker Y ∧
            (L = flat U ∨ ∃ r ∈ LinearMap.ker Y, L = skew U (b + r)) := by
  obtain ⟨b, hb⟩ := exists_diag Y h
  exact ⟨b, hb, fun L => flag_iff_exists Y L hb⟩

end Flag

end Gruppen2048.Binary.Third
