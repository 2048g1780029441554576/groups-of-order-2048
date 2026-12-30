module

public import Gruppen2048.PcSpaceTail

/-!
# Die induzierte Wirkung nach Weglassen der ersten Koordinate

Hält ein Basiswechsel den ersten Einheitsvektor fest, so erhält er den Kern
der Projektion `dropFirst`. Er induziert daher einen Basiswechsel des um eine
Dimension kleineren Raumes. Für eine lineare Gruppenwirkung, die den ersten
Einheitsvektor festhält, entsteht so wieder eine lineare Gruppenwirkung.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Hält `T` den ersten Einheitsvektor fest, so hängt die Projektion von `T x`
nur von der Projektion von `x` ab. -/
theorem dropFirst_congr {e : ℕ} (T : BasisChange (e+1))
    (hT : T (unit 0) = unit 0) {x y : Vec (e+1)}
    (h : dropFirst e x = dropFirst e y) :
    dropFirst e (T x) = dropFirst e (T y) := by
  -- Die Differenz liegt im Kern, und der Kern bleibt unter T erhalten.
  have hk : x - y ∈ (dropFirst e).ker := by
    rw [LinearMap.mem_ker, map_sub, h, sub_self]
  have hu : dropFirst e (unit 0 : Vec (e+1)) = 0 :=
    LinearMap.mem_ker.mp ((dropFirst_ker (unit 0 : Vec (e+1))).mpr (Or.inr rfl))
  have h0 : dropFirst e (T (x - y)) = 0 := by
    rcases (dropFirst_ker (x - y)).mp hk with hz | hz
    · rw [hz, map_zero T, map_zero]
    · rw [hz, hT]
      exact hu
  rw [map_sub T, map_sub] at h0
  exact sub_eq_zero.mp h0

/-- Ein Basiswechsel, der den ersten Einheitsvektor festhält, induziert einen
Basiswechsel auf den übrigen Koordinaten. -/
theorem exists_short_change {e : ℕ} (T : BasisChange (e+1))
    (hT : T (unit 0) = unit 0) :
    ∃ t : BasisChange e, ∀ v, dropFirst e (T v) = t (dropFirst e v) := by
  -- Es genügt ein mengentheoretischer Schnitt; die Linearität folgt aus
  -- der Unabhängigkeit von der Wahl des Urbilds.
  obtain ⟨s, hs⟩ : ∃ s : Vec e → Vec (e+1), ∀ w, dropFirst e (s w) = w :=
    ⟨Function.surjInv (dropFirst_surjective e),
      Function.surjInv_eq (dropFirst_surjective e)⟩
  -- Auch die Umkehrabbildung hält den ersten Einheitsvektor fest.
  have hsymm : T.symm (unit 0) = unit 0 := by
    have h := T.symm_apply_apply (unit 0)
    rw [hT] at h
    exact h
  have hadd : ∀ v w : Vec e, dropFirst e (T (s (v + w))) =
      dropFirst e (T (s v)) + dropFirst e (T (s w)) := by
    intro v w
    have h1 : dropFirst e (s (v + w)) = dropFirst e (s v + s w) := by
      rw [map_add, hs (v + w), hs v, hs w]
    have h2 := dropFirst_congr T hT h1
    rw [map_add T, map_add] at h2
    exact h2
  have hsmul : ∀ (r : F) (w : Vec e), dropFirst e (T (s (r • w))) =
      r • dropFirst e (T (s w)) := by
    intro r w
    have h1 : dropFirst e (s (r • w)) = dropFirst e (r • s w) := by
      rw [map_smul, hs (r • w), hs w]
    have h2 := dropFirst_congr T hT h1
    rw [map_smul T, map_smul] at h2
    exact h2
  have hleft : ∀ w : Vec e,
      dropFirst e (T.symm (s (dropFirst e (T (s w))))) = w := by
    intro w
    have h := dropFirst_congr T.symm hsymm (hs (dropFirst e (T (s w))))
    rw [T.symm_apply_apply, hs w] at h
    exact h
  have hright : ∀ w : Vec e,
      dropFirst e (T (s (dropFirst e (T.symm (s w))))) = w := by
    intro w
    have h := dropFirst_congr T hT (hs (dropFirst e (T.symm (s w))))
    rw [T.apply_symm_apply, hs w] at h
    exact h
  have hinter : ∀ v : Vec (e+1),
      dropFirst e (T v) = dropFirst e (T (s (dropFirst e v))) := by
    intro v
    exact dropFirst_congr T hT (hs (dropFirst e v)).symm
  exact ⟨{
    toFun := fun w => dropFirst e (T (s w))
    map_add' := hadd
    map_smul' := hsmul
    invFun := fun w => dropFirst e (T.symm (s w))
    left_inv := hleft
    right_inv := hright }, fun v => hinter v⟩

/-- Eine lineare Wirkung, die den ersten Einheitsvektor festhält, induziert
eine lineare Wirkung auf den übrigen Koordinaten. -/
theorem exists_short_action {A : Type} [Group A] {e : ℕ} (ρ : A →* BasisChange (e+1))
    (hf : ∀ a, ρ a (unit 0) = unit 0) :
    ∃ σ : A →* BasisChange e, ∀ a v, dropFirst e (ρ a v) = σ a (dropFirst e v) := by
  have hex : ∀ a : A, ∃ t : BasisChange e,
      ∀ v, dropFirst e (ρ a v) = t (dropFirst e v) :=
    fun a => exists_short_change (ρ a) (hf a)
  obtain ⟨t, ht⟩ : ∃ t : A → BasisChange e,
      ∀ a v, dropFirst e (ρ a v) = t a (dropFirst e v) :=
    ⟨fun a => Classical.choose (hex a), fun a => Classical.choose_spec (hex a)⟩
  -- Da die Projektion surjektiv ist, übertragen sich Eins und Produkt.
  have hone : t 1 = 1 := by
    apply LinearEquiv.ext
    intro w
    obtain ⟨v, rfl⟩ := dropFirst_surjective e w
    have h1 : ρ 1 v = v := by
      have h := congrArg (fun f : BasisChange (e+1) => f v) (map_one ρ)
      exact h
    have h := ht 1 v
    rw [h1] at h
    exact h.symm
  have hmul : ∀ a b : A, t (a * b) = t a * t b := by
    intro a b
    apply LinearEquiv.ext
    intro w
    obtain ⟨v, rfl⟩ := dropFirst_surjective e w
    have h1 : ρ (a * b) v = ρ a (ρ b v) := by
      have h := congrArg (fun f : BasisChange (e+1) => f v) (map_mul ρ a b)
      exact h
    have h := ht (a * b) v
    rw [h1, ht a, ht b] at h
    exact h.symm
  exact ⟨{ toFun := t, map_one' := hone, map_mul' := hmul }, fun a v => ht a v⟩

end Gruppen2048.Binary.Space
