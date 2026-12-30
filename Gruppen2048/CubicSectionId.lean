module

public import Gruppen2048.CubicLineBits

/-! Der Abschnitt `K/I` unter der Identität, seine Dimension und die
Dimension des Kerns einer nichttrivialen Linearform. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]

omit [Module.Finite F V] in
/-- Die Identität induziert auf jedem Abschnitt `K/I` die Identität. -/
theorem section_id (I K : Submodule F V)
    (hi : Stable (LinearMap.id : V →ₗ[F] V) I)
    (hk : Stable (LinearMap.id : V →ₗ[F] V) K) :
    sectionMap LinearMap.id I K hi hk = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (I.comap K.subtype).mkQ_surjective z
  -- Die Einschränkung der Identität auf `K` ist die Identität.
  have hx : inside (LinearMap.id : V →ₗ[F] V) K hk x = x := Subtype.ext rfl
  have h := induced_mk (inside (LinearMap.id : V →ₗ[F] V) K hk)
    (I.comap K.subtype) (inside_stable LinearMap.id I K hi hk) x
  exact h.trans (congrArg (fun w : K => (I.comap K.subtype).mkQ w) hx)

/-- Die Dimension des Abschnitts `K/I` ist die Differenz der Dimensionen. -/
theorem section_dim (I K : Submodule F V) (h : I ≤ K) :
    Module.finrank F (SectionSpace I K) =
      Module.finrank F K - Module.finrank F I := by
  have h1 : Module.finrank F (SectionSpace I K) +
      Module.finrank F (I.comap K.subtype) = Module.finrank F K :=
    Submodule.finrank_quotient_add_finrank (I.comap K.subtype)
  rw [inside_dim I K h] at h1
  exact Nat.eq_sub_of_add_eq h1

/-- Der Kern einer nichttrivialen Linearform hat Kodimension eins. -/
theorem ker_dim_dual (y : Module.Dual F V) (hy : y ≠ 0) :
    Module.finrank F (LinearMap.ker y) = Module.finrank F V - 1 := by
  -- Es gibt einen Vektor, auf dem `y` nicht verschwindet.
  have hex : ∃ x : V, y x ≠ 0 := by
    by_contra hn
    apply hy
    apply LinearMap.ext
    intro x
    by_contra hz
    exact hn ⟨x, hz⟩
  obtain ⟨x, hx⟩ := hex
  -- Durch Skalieren dieses Vektors wird jeder Wert angenommen.
  have hr : LinearMap.range y = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro c
    apply LinearMap.mem_range.mpr
    refine ⟨(c * (y x)⁻¹) • x, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  have h1 : Module.finrank F (LinearMap.range y) = 1 := by
    rw [hr, finrank_top, Module.finrank_self]
  -- Dimensionsformel für Bild und Kern.
  have h2 : Module.finrank F (LinearMap.range y) +
      Module.finrank F (LinearMap.ker y) = Module.finrank F V :=
    LinearMap.finrank_range_add_finrank_ker y
  omega

end Gruppen2048.Binary.Third.Interval
