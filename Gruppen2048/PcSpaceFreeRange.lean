module

public import Gruppen2048.PcSpaceAvoid

/-!
# Bahnen freier Spalten und Bahnen ihrer Bilder

Eine Spaltenabbildung meidet den Unterraum `K` genau dann, wenn ihr Bild den
vollen Rang `k` hat und `K` nur in der Null schneidet. Daher stimmt die Zahl
der Bahnen freier Spalten mit der Zahl der Bahnen derjenigen Unterräume vom
Rang `k` überein, die zu `K` disjunkt sind.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Eine Abbildung meidet `K` genau dann, wenn ihr Bild Rang `k` hat und
zu `K` disjunkt ist. -/
theorem free_avoids_iff {d k : ℕ} (K : Plane d) (f : Columns d k) :
    Avoids K f ↔ freePredicate K k (LinearMap.range f) := by
  change Avoids K f ↔
    rankOf (LinearMap.range f) = k ∧ Disjoint K (LinearMap.range f)
  have e : Module.finrank F (Vec k) = k := Module.finrank_fin_fun F
  -- Der Rangsatz verbindet den Rang des Bildes mit dem Rang des Kerns.
  have s : rankOf (LinearMap.range f) + Module.finrank F (LinearMap.ker f) =
      Module.finrank F (Vec k) := LinearMap.finrank_range_add_finrank_ker f
  constructor
  · intro h
    have hk : LinearMap.ker f = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      apply h x
      rw [hx]
      exact K.zero_mem
    have z : Module.finrank F (LinearMap.ker f) = 0 :=
      Submodule.finrank_eq_zero.mpr hk
    refine ⟨by omega, ?_⟩
    apply Submodule.disjoint_def.mpr
    intro v hv hr
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hr
    have hxK : f x ∈ K := by
      rw [hx]
      exact hv
    have hx0 : x = 0 := h x hxK
    rw [← hx, hx0, map_zero]
  · rintro ⟨hr, hd⟩ x hx
    have z : Module.finrank F (LinearMap.ker f) = 0 := by omega
    have hk : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp z
    have h0 : f x = 0 :=
      Submodule.disjoint_def.mp hd (f x) hx (LinearMap.mem_range.mpr ⟨x, rfl⟩)
    exact LinearMap.ker_eq_bot'.mp hk x h0

/-- Das Bild einer freien Spaltenabbildung als zu `K` disjunkter Unterraum
vom Rang `k`. -/
noncomputable def freeImage {d k : ℕ} {K : Plane d} (f : FreeColumns K k) :
    {U : Plane d // freePredicate K k U} :=
  ⟨LinearMap.range f.val, (free_avoids_iff K f.val).mp f.property⟩

/-- Die Bahnrelation der gemeinsamen Wirkung auf den freien Spalten. -/
noncomputable abbrev freeRel {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    {K : Plane d} (hp : Preserves ρ K) (k : ℕ) : Setoid (FreeColumns K k) :=
  letI := freeAction ρ hp k
  MulAction.orbitRel (A × BasisChange k) (FreeColumns K k)

/-- Freie Spalten sind genau dann äquivalent, wenn sie es als gewöhnliche
Spaltenabbildungen sind. -/
theorem freeRel_iff {A : Type} [Group A] {d k : ℕ} (ρ : A →* BasisChange d)
    {K : Plane d} (hp : Preserves ρ K) (f g : FreeColumns K k) :
    (freeRel ρ hp k).r f g ↔ (columnsRel ρ k).r f.val g.val := by
  refine Iff.trans ?_ (columnsRel_iff ρ f.val g.val).symm
  letI := freeAction ρ hp k
  change f ∈ MulAction.orbit (A × BasisChange k) g ↔ _
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h := congrArg Subtype.val hc
    exact ⟨c, fun x => LinearMap.congr_fun h x⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, Subtype.ext (LinearMap.ext (fun x => hc x))⟩

/-- Freie Spalten sind genau dann äquivalent, wenn ihre Bilder es sind. -/
theorem freeRel_iff_image {A : Type} [Group A] {d k : ℕ} (ρ : A →* BasisChange d)
    {K : Plane d} (hp : Preserves ρ K) (f g : FreeColumns K k) :
    (freeRel ρ hp k).r f g ↔
      (imageRel ρ (freePredicate K k)).r (freeImage f) (freeImage g) := by
  -- Beide Bildrelationen haben dieselbe punktweise Beschreibung.
  have h : (freeRel ρ hp k).r f g ↔
      ∃ a : A, ∀ v, v ∈ LinearMap.range f.val ↔ ρ a v ∈ LinearMap.range g.val :=
    (freeRel_iff ρ hp f g).trans (columnsRel_iff_image ρ f.val g.val)
  exact h

/-- Die vom Bild induzierte Abbildung von den Bahnen freier Spalten in die
Bahnen der zu `K` disjunkten Unterräume vom Rang `k`. -/
noncomputable def freeClass {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    {K : Plane d} (hp : Preserves ρ K) (k : ℕ) :
    Quotient (freeRel ρ hp k) → Spaces ρ (freePredicate K k) :=
  Quotient.lift
    (fun f : FreeColumns K k =>
      Quotient.mk (imageRel ρ (freePredicate K k)) (freeImage f))
    (fun f g h => Quotient.sound ((freeRel_iff_image ρ hp f g).mp h))

/-- Verschiedene Bahnen freier Spalten haben verschiedene Bahnen von Bildern. -/
theorem freeClass_injective {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    {K : Plane d} (hp : Preserves ρ K) (k : ℕ) :
    Function.Injective (freeClass ρ hp k) := by
  intro x y h
  obtain ⟨f, rfl⟩ := Quotient.exists_rep x
  obtain ⟨g, rfl⟩ := Quotient.exists_rep y
  have e : Quotient.mk (imageRel ρ (freePredicate K k)) (freeImage f) =
      Quotient.mk (imageRel ρ (freePredicate K k)) (freeImage g) := h
  exact Quotient.sound ((freeRel_iff_image ρ hp f g).mpr (Quotient.exact e))

/-- Jeder zu `K` disjunkte Unterraum vom Rang `k` ist das Bild freier Spalten. -/
theorem freeImage_surjective {d k : ℕ} {K : Plane d}
    (U : {U : Plane d // freePredicate K k U}) :
    ∃ f : FreeColumns K k, freeImage f = U := by
  have hU : rankOf U.val = k ∧ Disjoint K U.val := U.property
  obtain ⟨f, hf⟩ := realize_range (k := k) U.val hU.1.le
  have hA : Avoids K f := by
    apply (free_avoids_iff K f).mpr
    rw [hf]
    exact U.property
  exact ⟨⟨f, hA⟩, Subtype.ext hf⟩

/-- Jede Bahn zu `K` disjunkter Unterräume vom Rang `k` tritt als Bahn eines
Bildes auf. -/
theorem freeClass_surjective {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    {K : Plane d} (hp : Preserves ρ K) (k : ℕ) :
    Function.Surjective (freeClass ρ hp k) := by
  intro q
  obtain ⟨U, rfl⟩ := Quotient.exists_rep q
  obtain ⟨f, e⟩ := freeImage_surjective U
  refine ⟨Quotient.mk (freeRel ρ hp k) f, ?_⟩
  change Quotient.mk (imageRel ρ (freePredicate K k)) (freeImage f) =
    Quotient.mk (imageRel ρ (freePredicate K k)) U
  rw [e]

/-- Die Bahnen freier Spalten entsprechen genau den Bahnen ihrer Bilder. -/
theorem freeClass_bijective {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    {K : Plane d} (hp : Preserves ρ K) (k : ℕ) :
    Function.Bijective (freeClass ρ hp k) :=
  ⟨freeClass_injective ρ hp k, freeClass_surjective ρ hp k⟩

/-- Die Zahl der Bahnen freier Spalten ist die Zahl der Bahnen von Unterräumen
vom Rang `k`, die zu `K` disjunkt sind. -/
theorem free_range_orbits {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d)
    {K : Plane d} (hp : Preserves ρ K) (k : ℕ) :
    freeOrbits ρ hp k = number ρ (freePredicate K k) := by
  change Nat.card (Quotient (freeRel ρ hp k)) =
    Nat.card (Spaces ρ (freePredicate K k))
  exact Nat.card_congr (Equiv.ofBijective (freeClass ρ hp k) (freeClass_bijective ρ hp k))

end Gruppen2048.Binary.Space
