module

public import Gruppen2048.PcLastLayer

/-!
# Surjektivität über der Elterngruppe

Bei einem nichtleeren Elternprofil liegt die letzte Schicht in P₁.
Jedes Element unterscheidet sich von einem Element des Bildes nur um
einen zentralen Faktor mit Quadrat eins. Folglich enthält das Bild alle
Quadrate und damit P₁ sowie die gesamte letzte Schicht.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {A G H : Type} [Group A] [Group G] [Group H] [Finite G] {p : List ℕ} {k : ℕ}

/-- Es genügt, dass die Zusammensetzung mit der Projektion auf die
Elterngruppe surjektiv ist. -/
theorem HasShape.layer_surjective [Finite H]
    (hg : HasShape G (p ++ [k])) (hh : HasShape H p) (hpos : 0 < p.length)
    (π : G →* H) (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2 ^ k)
    (f : A →* G) (hf : Function.Surjective (π.comp f)) : Function.Surjective f := by
  have he := hg.layer_ker_eq hh π hπ hk
  have hdecomp (g : G) : ∃ a : A, ∃ z ∈ series G p.length, g = f a * z := by
    obtain ⟨a,ha⟩ := hf (π g)
    change π (f a) = π g at ha
    refine ⟨a,(f a)⁻¹ * g,?_,(mul_inv_cancel_left _ _).symm⟩
    rw [← he, MonoidHom.mem_ker, map_mul, map_inv, ha, inv_mul_cancel]
  obtain ⟨hsq,hz⟩ := (series_succ_eq_bot_iff p.length).mp hg.last_layer.2
  have hr : series G 1 ≤ f.range := by
    rw [series_one_eq]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨a,z,hz',rfl⟩ := hdecomp g
    have hc : Commute (f a) z := Subgroup.mem_center_iff.mp (hz hz') (f a)
    exact MonoidHom.mem_range.mpr ⟨a ^ 2, by rw [map_pow, hc.mul_pow, hsq z hz', mul_one]⟩
  intro g
  obtain ⟨a,z,hz',rfl⟩ := hdecomp g
  exact MonoidHom.mem_range.mp (f.range.mul_mem (MonoidHom.mem_range.mpr ⟨a,rfl⟩)
    (hr (series_antitone hpos hz')))

/-- Bei gleicher Ordnung der beiden Gruppen ist die Abbildung bijektiv. -/
theorem HasShape.layer_bijective [Finite H]
    (hg : HasShape G (p ++ [k])) (hh : HasShape H p) (hpos : 0 < p.length)
    (π : G →* H) (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2 ^ k)
    (f : A →* G) (hf : Function.Surjective (π.comp f)) (hc : Nat.card A = Nat.card G) :
    Function.Bijective f := by
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hc]; exact Nat.card_pos.ne')
  exact (Nat.bijective_iff_surjective_and_card f).mpr
    ⟨hg.layer_surjective hh hpos π hπ hk f hf,hc⟩

end Gruppen2048.PC
