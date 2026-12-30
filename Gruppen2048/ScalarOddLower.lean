module

public import Gruppen2048.ScalarLower

/-!
# Skalare quadratische Formen in ungerader Dimension

Eine zusätzliche Nullebene vervierfacht beide Komponenten der Signatur.
So bleiben alle bisherigen Beispiele unterscheidbar. Drei neue Beispiele
haben jeweils ein eindimensionales Radikal und eine positive, negative
oder verschwindende Nullstellenbilanz. Sie sind deshalb auch von allen
durch Nullebenen erweiterten Beispielen verschieden.
-/

@[expose] public section

namespace Gruppen2048.Binary

namespace ScalarOddLower

open ScalarLower

private theorem transport {U : Type} [AddCommGroup U] [Module F U] [Fintype U]
    [Module.Free F U] [Module.Finite F U]
    {d : ℕ} {s : ℕ × ℤ} (hd : Module.finrank F U = d) (hs : Realized U s) :
    Realized (Vec d) s := by
  have he : Module.finrank F (Vec d) = Module.finrank F U := by
    simp only [Vec, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hd]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq he
  obtain ⟨q, hq, h⟩ := hs
  refine ⟨fun x ↦ q (e x), ⟨by simp only [map_zero, hq.1], ?_⟩,
    (signature_iso e _ q (fun _ ↦ rfl)).trans h⟩
  intro x y z
  simp only [polar, map_add]
  exact hq.2 (e x) (e y) (e z)

private abbrev Example (n : ℕ) (s : ℕ × ℤ) := Realized (Vec (2 * n + 1)) s

private theorem base_zero : Example 0 (2, 2) :=
  transport (U := F) (Module.finrank_self F)
    ⟨fun _ ↦ 0, by unfold IsQuad; decide, by decide⟩

private theorem base_linear : Example 0 (2, 0) :=
  transport (U := F) (Module.finrank_self F)
    ⟨fun x ↦ x, by unfold IsQuad; decide, by decide⟩

private theorem add_plane {n : ℕ} {p s : ℕ × ℤ}
    (hp : Realized Plane p) (hs : Example n s) : Example (n + 1) (p * s) := by
  apply transport _ (combine hp hs)
  simp only [Plane, Vec, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

/-- Durch Hinzufügen hyperbolischer Ebenen bleibt die Radikalgröße zwei.
Die Bilanz bleibt null oder verdoppelt sich. -/
private theorem minimal_radical (n : ℕ) :
    Example n (2, 0) ∧ ∃ z : ℤ, 0 < z ∧ Example n (2, z) := by
  induction n with
  | zero => exact ⟨base_linear, 2, by decide, base_zero⟩
  | succ n ih =>
    obtain ⟨hl, z, hz, hp⟩ := ih
    exact ⟨add_plane hyperbolic_plane hl, 2 * z, by omega, add_plane hyperbolic_plane hp⟩

private def inflate (s : ℕ × ℤ) : ℕ × ℤ := (4, 4) * s

private theorem inflate_injective : Function.Injective inflate := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [inflate, Prod.mk_mul_mk, Prod.mk.injEq] at h ⊢
  omega

private theorem examples (n : ℕ) :
    ∃ S : Finset (ℕ × ℤ), S.card = 3 * n + 2 ∧ ∀ s ∈ S, 2 ≤ s.1 ∧ Example n s := by
  induction n with
  | zero =>
    refine ⟨{(2, 2), (2, 0)}, by decide, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro s (rfl | rfl)
    · exact ⟨le_rfl, base_zero⟩
    · exact ⟨le_rfl, base_linear⟩
  | succ n ih =>
    obtain ⟨S, hcard, hS⟩ := ih
    let T := S.image inflate
    have hT : T.card = 3 * n + 2 := (Finset.card_image_of_injective S inflate_injective).trans hcard
    have skip (z : ℤ) : (2, z) ∉ T := by
      intro h
      obtain ⟨s, hs, he⟩ := Finset.mem_image.mp h
      have hrad := congrArg Prod.fst he
      change 4 * s.1 = 2 at hrad
      omega
    obtain ⟨hl, z, hz, hp⟩ := minimal_radical n
    have hm : (2, -2 * z) ∉ insert (2, 0) T := by
      simp only [Finset.mem_insert, Prod.mk.injEq, skip, or_false, true_and]
      omega
    have hpos : (2, 2 * z) ∉ insert (2, -2 * z) (insert (2, 0) T) := by
      simp only [Finset.mem_insert, Prod.mk.injEq, skip, or_false, true_and]
      omega
    refine ⟨insert (2, 2 * z) (insert (2, -2 * z) (insert (2, 0) T)), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hpos, Finset.card_insert_of_notMem hm,
        Finset.card_insert_of_notMem (skip 0), hT]
      omega
    · intro s hs
      simp only [Finset.mem_insert] at hs
      rcases hs with rfl | rfl | rfl | hs
      · exact ⟨le_rfl, add_plane hyperbolic_plane hp⟩
      · exact ⟨le_rfl, add_plane anisotropic_plane hp⟩
      · exact ⟨le_rfl, add_plane hyperbolic_plane hl⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨hr, hq⟩ := hS t ht
        refine ⟨?_, add_plane zero_plane hq⟩
        change 2 ≤ 4 * t.1
        omega

end ScalarOddLower

open ScalarLower ScalarOddLower in
/-- In Dimension 2n+1 treten mindestens 3n+2 Isometrieklassen auf,
einschließlich der Nullform. -/
theorem scalar_lower_odd (n : ℕ) : 3 * n + 2 ≤ Nat.card (ScalarTypes (2 * n + 1)) := by
  obtain ⟨S, hcard, hs⟩ := examples n
  have hr (i : S) : ∃ q : Scalar (2 * n + 1), signature q.val = i.val := by
    obtain ⟨q, hq, h⟩ := (hs i.val i.property).2
    exact ⟨⟨q, hq⟩, h⟩
  choose q hq using hr
  have hinj : Function.Injective (fun i ↦ scalarClass (q i)) := by
    intro i j h
    obtain ⟨e, he⟩ := (scalarClass_eq _ _).mp h
    apply Subtype.ext
    rw [← hq i, ← hq j]
    exact signature_iso e _ _ he
  have bound := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe, hcard] at bound

theorem scalar_nine_lower : 14 ≤ Nat.card (ScalarTypes 9) := scalar_lower_odd 4

end Gruppen2048.Binary
