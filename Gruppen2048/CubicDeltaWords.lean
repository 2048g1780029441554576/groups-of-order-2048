module

public import Gruppen2048.CubicLineBits
public import Gruppen2048.CubicRawSpan

/-! Die Spalten eines Operators `f` liegen als Bitmuster vor. Das Umschalten
des Diagonalbits liefert die Spalten von `f - id`. Diese Zahlen bleiben unter
der Schranke `2^m`, und die zugehörigen Vektoren erzeugen genau das Bild
von `f - id`. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {m : ℕ}

/-- Über dem Zweierkörper ist jeder Vektor zu sich selbst invers. -/
theorem deltaWords_add_self (v : V) : v + v = 0 := by
  have h : (1 + 1 : F) = 0 := by decide
  calc
    v + v = (1 + 1 : F) • v := by rw [add_smul, one_smul]
    _ = (0 : F) • v := by rw [h]
    _ = 0 := zero_smul F v

/-- Über dem Zweierkörper stimmen Differenz und Summe überein. -/
theorem deltaWords_sub_eq_add (a b : V) : a - b = a + b := by
  rw [sub_eq_iff_eq_add, add_assoc, deltaWords_add_self, add_zero]

/-- Eine Zweierpotenz kodiert den zugehörigen Einheitsvektor. -/
theorem deltaWords_unpack_pow (p : Fin m) : unpack m (2 ^ p.val) = unit p := by
  funext j
  change (if (2 ^ p.val).testBit j.val then (1 : F) else 0) =
    if p = j then (1 : F) else 0
  by_cases h : p = j
  · subst h
    simp
  · have h' : ¬ p.val = j.val := fun e => h (Fin.ext e)
    simp [h, h']

/-- Zu jeder Koordinate gehört ein Eintrag der Differenzliste. -/
theorem deltaWord_mem (fs : List ℕ) (p : Fin m) :
    fs[p.val]! ^^^ 2 ^ p.val ∈ deltaWords m fs := by
  unfold deltaWords
  exact List.mem_map.mpr ⟨p.val, List.mem_range.mpr p.isLt, rfl⟩

/-- Jeder Eintrag der Differenzliste gehört zu einer Koordinate. -/
theorem deltaWord_exists {fs : List ℕ} {a : ℕ} (ha : a ∈ deltaWords m fs) :
    ∃ p : Fin m, a = fs[p.val]! ^^^ 2 ^ p.val := by
  unfold deltaWords at ha
  obtain ⟨p, hp, hpa⟩ := List.mem_map.mp ha
  exact ⟨⟨p, List.mem_range.mp hp⟩, hpa.symm⟩

/-- Der Eintrag an der Stelle `p` kodiert das Bild des `p`-ten
Koordinatenvektors unter `f - id`. -/
theorem deltaWord_unit {C : V ≃ₗ[F] Vec m} {f : V →ₗ[F] V} {fs : List ℕ}
    (hf : Represents C f fs) (p : Fin m) :
    C ((f - LinearMap.id : V →ₗ[F] V) (C.symm (unit p))) =
      unpack m (fs[p.val]! ^^^ 2 ^ p.val) := by
  obtain ⟨_, _, hact⟩ := hf
  rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    LinearEquiv.apply_symm_apply, hact p, unpack_xor, deltaWords_unpack_pow]
  exact deltaWords_sub_eq_add _ _

/-- Alle Einträge der Differenzliste passen in `m` Bits. -/
theorem deltaWords_bound {C : V ≃ₗ[F] Vec m} {f : V →ₗ[F] V} {fs : List ℕ}
    (hf : Represents C f fs) : ∀ a ∈ deltaWords m fs, a < 2 ^ m := by
  intro a ha
  obtain ⟨hlen, hbound, _⟩ := hf
  obtain ⟨p, rfl⟩ := deltaWord_exists ha
  have hp : p.val < fs.length := by
    rw [hlen]
    exact p.isLt
  have hcol : fs[p.val]! < 2 ^ m := by
    rw [getElem!_pos fs p.val hp]
    exact hbound _ (List.getElem_mem hp)
  have hpow : 2 ^ p.val < 2 ^ m := Nat.pow_lt_pow_right (by decide) p.isLt
  exact Nat.xor_lt_two_pow hcol hpow

/-- Der Wert einer linearen Abbildung ist durch ihre Werte auf den
Koordinatenvektoren bestimmt. -/
theorem deltaWords_apply_sum (C : V ≃ₗ[F] Vec m) (g : V →ₗ[F] V) (w : V) :
    g w = ∑ p : Fin m, C w p • g (C.symm (unit p)) := by
  calc
    g w = g (∑ p : Fin m, C w p • C.symm (unit p)) := by
      rw [sum_coord_unit C w]
    _ = ∑ p : Fin m, C w p • g (C.symm (unit p)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ => map_smul g (C w p) (C.symm (unit p))

/-- Die Vektoren der Differenzliste erzeugen genau das Bild von `f - id`. -/
theorem deltaWords_span {C : V ≃ₗ[F] Vec m} {f : V →ₗ[F] V} {fs : List ℕ}
    (hf : Represents C f fs) :
    Submodule.span F (vectors C (deltaWords m fs)) =
      LinearMap.range (f - LinearMap.id) := by
  apply le_antisymm
  · -- Jeder Erzeuger ist das Bild eines Koordinatenvektors.
    refine Submodule.span_le.mpr ?_
    intro v hv
    obtain ⟨a, ha, hva⟩ := hv
    obtain ⟨p, rfl⟩ := deltaWord_exists ha
    change v ∈ LinearMap.range (f - LinearMap.id)
    refine LinearMap.mem_range.mpr ⟨C.symm (unit p), ?_⟩
    apply C.injective
    exact (deltaWord_unit hf p).trans hva.symm
  · -- Jedes Bild ist eine Linearkombination der Erzeuger.
    intro v hv
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
    rw [deltaWords_apply_sum C (f - LinearMap.id) w]
    refine Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    change ∃ x ∈ deltaWords m fs,
      C ((f - LinearMap.id : V →ₗ[F] V) (C.symm (unit p))) = unpack m x
    exact ⟨fs[p.val]! ^^^ 2 ^ p.val, deltaWord_mem fs p, deltaWord_unit hf p⟩

end Gruppen2048.Binary.Third.Pairing
