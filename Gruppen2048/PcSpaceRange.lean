module

public import Gruppen2048.PcSpaceDefs
public import Gruppen2048.PcSpaceSource

/-!
# Bahnen von Spaltenabbildungen und Bahnen ihrer Bilder

Zwei lineare Abbildungen `Vec k → Vec d` liegen genau dann in derselben Bahn
unter `A × BasisChange k`, wenn ihre Bilder unter `A` äquivalent sind.
Daher stimmt die Zahl dieser Bahnen mit der Zahl der Bahnen von Unterräumen
der Dimension höchstens `k` überein.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Das Bild einer Abbildung aus dem `k`-dimensionalen Raum hat Rang höchstens `k`. -/
theorem rank_range_le {d k : ℕ} (f : Columns d k) : rankOf (LinearMap.range f) ≤ k := by
  have h := LinearMap.finrank_range_le f
  have e : Module.finrank F (Vec k) = k := Module.finrank_fin_fun F
  exact h.trans e.le

/-- Das Bild als Unterraum mit beschränktem Rang. -/
noncomputable def imageOf {d k : ℕ} (f : Columns d k) : {U : Plane d // rankOf U ≤ k} :=
  ⟨LinearMap.range f, rank_range_le f⟩

/-- Die Bahnrelation der gemeinsamen Wirkung auf den Spaltenabbildungen. -/
noncomputable abbrev columnsRel {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d) (k : ℕ) :
    Setoid (Columns d k) :=
  letI := columnsAction ρ k
  MulAction.orbitRel (A × BasisChange k) (Columns d k)

/-- Die Wirkung des Inversen hebt die Wirkung auf. -/
theorem act_inv_act {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d) (a : A) (v : Vec d) :
    ρ a⁻¹ (ρ a v) = v := by
  have h : ρ a⁻¹ * ρ a = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  exact DFunLike.congr_fun h v

/-- Die Wirkung hebt die Wirkung des Inversen auf. -/
theorem act_act_inv {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d) (a : A) (v : Vec d) :
    ρ a (ρ a⁻¹ v) = v := by
  have h : ρ a * ρ a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  exact DFunLike.congr_fun h v

/-- Punktweise Beschreibung der Bahnrelation auf den Spaltenabbildungen. -/
theorem columnsRel_iff {A : Type} [Group A] {d k : ℕ} (ρ : A →* BasisChange d)
    (f g : Columns d k) :
    (columnsRel ρ k).r f g ↔
      ∃ c : A × BasisChange k, ∀ x, ρ c.1 (g (c.2.symm x)) = f x := by
  letI := columnsAction ρ k
  change f ∈ MulAction.orbit (A × BasisChange k) g ↔ _
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun x => LinearMap.congr_fun hc x⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, LinearMap.ext (fun x => hc x)⟩

/-- Zwei Spaltenabbildungen sind genau dann äquivalent, wenn ihre Bilder es sind. -/
theorem columnsRel_iff_image {A : Type} [Group A] {d k : ℕ} (ρ : A →* BasisChange d)
    (f g : Columns d k) :
    (columnsRel ρ k).r f g ↔
      (imageRel ρ (fun U : Plane d => rankOf U ≤ k)).r (imageOf f) (imageOf g) := by
  rw [columnsRel_iff]
  constructor
  · rintro ⟨c, hc⟩
    -- Das Gruppenelement `c.1` führt das Bild von `g` in das Bild von `f` über.
    have h : ∃ a : A, ∀ v, v ∈ LinearMap.range g ↔ ρ a v ∈ LinearMap.range f := by
      refine ⟨c.1, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
      · obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hv
        have e : f (c.2 x) = ρ c.1 (g x) := by
          rw [← hc (c.2 x), c.2.symm_apply_apply]
        exact LinearMap.mem_range.mpr ⟨c.2 x, by rw [e, hx]⟩
      · obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hv
        exact LinearMap.mem_range.mpr
          ⟨c.2.symm x, (ρ c.1).injective ((hc x).trans hx)⟩
    exact (imageRel ρ (fun U : Plane d => rankOf U ≤ k)).iseqv.symm h
  · intro h
    obtain ⟨a, ha⟩ :
        ∃ a : A, ∀ v, v ∈ LinearMap.range f ↔ ρ a v ∈ LinearMap.range g := h
    -- Nach Verschieben mit `a` haben beide Abbildungen dasselbe Bild.
    have hr : LinearMap.range ((ρ a).toLinearMap.comp f) = LinearMap.range g := by
      apply Submodule.ext
      intro w
      constructor
      · intro hw
        obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hw
        have e : ρ a (f x) = w := hx
        rw [← e]
        exact (ha (f x)).mp (LinearMap.mem_range.mpr ⟨x, rfl⟩)
      · intro hw
        have e : ρ a (ρ a⁻¹ w) = w := act_act_inv ρ a w
        have hv : ρ a⁻¹ w ∈ LinearMap.range f := (ha _).mpr (by rw [e]; exact hw)
        obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hv
        refine LinearMap.mem_range.mpr ⟨x, ?_⟩
        change ρ a (f x) = w
        rw [hx, e]
    obtain ⟨b, hb⟩ := source_change ((ρ a).toLinearMap.comp f) g hr
    refine ⟨(a⁻¹, b.symm), fun x => ?_⟩
    have hx : ρ a (f x) = g (b x) := hb x
    change ρ a⁻¹ (g (b x)) = f x
    rw [← hx]
    exact act_inv_act ρ a (f x)

/-- Die vom Bild induzierte Abbildung zwischen den beiden Bahnenräumen. -/
noncomputable def imageClass {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d) (k : ℕ) :
    Quotient (columnsRel ρ k) → Spaces ρ (fun U : Plane d => rankOf U ≤ k) :=
  Quotient.lift
    (fun f : Columns d k =>
      Quotient.mk (imageRel ρ (fun U : Plane d => rankOf U ≤ k)) (imageOf f))
    (fun f g h => Quotient.sound ((columnsRel_iff_image ρ f g).mp h))

/-- Verschiedene Bahnen von Abbildungen haben verschiedene Bahnen von Bildern. -/
theorem imageClass_injective {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d) (k : ℕ) :
    Function.Injective (imageClass ρ k) := by
  intro x y h
  obtain ⟨f, rfl⟩ := Quotient.exists_rep x
  obtain ⟨g, rfl⟩ := Quotient.exists_rep y
  have e : Quotient.mk (imageRel ρ (fun U : Plane d => rankOf U ≤ k)) (imageOf f) =
      Quotient.mk (imageRel ρ (fun U : Plane d => rankOf U ≤ k)) (imageOf g) := h
  exact Quotient.sound ((columnsRel_iff_image ρ f g).mpr (Quotient.exact e))

/-- Jede Bahn von Unterräumen kleinen Ranges tritt als Bahn eines Bildes auf. -/
theorem imageClass_surjective {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d) (k : ℕ) :
    Function.Surjective (imageClass ρ k) := by
  intro q
  obtain ⟨U, rfl⟩ := Quotient.exists_rep q
  obtain ⟨f, hf⟩ := realize_range (k := k) U.val U.property
  have e : imageOf f = U := Subtype.ext hf
  refine ⟨Quotient.mk (columnsRel ρ k) f, ?_⟩
  change Quotient.mk (imageRel ρ (fun U : Plane d => rankOf U ≤ k)) (imageOf f) =
    Quotient.mk (imageRel ρ (fun U : Plane d => rankOf U ≤ k)) U
  rw [e]

/-- Die Bahnen der Abbildungen entsprechen genau den Bahnen ihrer Bilder. -/
theorem imageClass_bijective {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d) (k : ℕ) :
    Function.Bijective (imageClass ρ k) :=
  ⟨imageClass_injective ρ k, imageClass_surjective ρ k⟩

/-- Die Zahl aller Bahnen linearer Abbildungen ist die Zahl der Bahnen von
Unterräumen, deren Rang höchstens `k` ist. -/
theorem range_orbits {A : Type} [Group A] {d : ℕ} (ρ : A →* BasisChange d) (k : ℕ) :
    allOrbits ρ k = number ρ (fun U => rankOf U ≤ k) := by
  change Nat.card (Quotient (columnsRel ρ k)) =
    Nat.card (Spaces ρ (fun U : Plane d => rankOf U ≤ k))
  exact Nat.card_congr (Equiv.ofBijective (imageClass ρ k) (imageClass_bijective ρ k))

end Gruppen2048.Binary.Space
