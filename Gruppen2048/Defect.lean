module

public import Gruppen2048.AllMaps
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Aufteilung der Bahnen nach dem Bildrang

Jede injektive lineare Abbildung von k nach k+1 Dimensionen leistet für
die Bahnen dasselbe wie das Anhängen einer Nullkoordinate. Ihre Bildbahn
ist genau dann gleich einer zweiten solchen Bahn, wenn bereits die beiden
Ausgangsbahnen gleich sind. Der Beweis berücksichtigt, dass ein Basiswechsel
im größeren Raum die gewählte Hyperebene nicht erhalten muss.

Die eingebetteten Bahnen erfassen genau die Abbildungen, deren Werte einen
echten Unterraum erzeugen. Die übrigen Bahnen entsprechen den vollen Familien.
-/

@[expose] public section

namespace Gruppen2048.Binary

namespace Defect

variable {d k m : ℕ}

/-- Zwei Einbettungen desselben Raums lassen sich durch einen Basiswechsel
im Zielraum ineinander überführen. -/
private theorem align {U : Type} [AddCommGroup U] [Module F U]
    (f g : U →ₗ[F] Vec m) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ a : BasisChange m, ∀ x, a (f x) = g x := by
  let e := LinearEquiv.ofInjective f hf
  let e' := LinearEquiv.ofInjective g hg
  obtain ⟨a, ha⟩ := Submodule.exists_linearEquiv_restrict_eq (e.symm.trans e')
  refine ⟨a, fun x ↦ ?_⟩
  have he := ha (e x)
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at he
  exact he.symm

/-- Nur auf dem Urbild des Schnitts der beiden Bildräume ist die Zuordnung
f(x) = g(y) vorgegeben. Dort ist sie injektiv und lässt sich fortsetzen. -/
private theorem pullback {f g : Vec k →ₗ[F] Vec m}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ a : BasisChange k, ∀ x y, f x = g y → a x = y := by
  let S := g.range.comap f
  let r : S →ₗ[F] g.range := (f.comp S.subtype).codRestrict g.range fun x ↦ x.property
  let t := (LinearEquiv.ofInjective g hg).symm.toLinearMap.comp r
  have ht (x : S) : g (t x) = f x :=
    LinearEquiv.ofInjective_symm_apply g (h := hg) (r x)
  have hinj : Function.Injective t := by
    intro x y he
    apply Subtype.ext
    apply hf
    rw [← ht x, ← ht y, he]
  obtain ⟨a, ha⟩ := align S.subtype t S.subtype_injective hinj
  refine ⟨a, fun x y hxy ↦ ?_⟩
  let z : S := ⟨x, ⟨y, hxy.symm⟩⟩
  exact (ha z).trans (hg ((ht z).trans hxy))

/-- Lineare Nachkomposition erhält die quadratische Identität. -/
private def post (e : Vec k →ₗ[F] Vec m) (q : AllMaps d k) : AllMaps d m :=
  ⟨fun x ↦ e (q.val x), by
    refine ⟨by simp only [q.property.1, map_zero], ?_⟩
    intro x y z
    simpa only [map_add, map_sub] using congrArg e (q.property.2 x y z)⟩

private theorem post_class_iff (e : Vec k →ₗ[F] Vec m) (he : Function.Injective e)
    (q r : AllMaps d k) :
    allClass (post e q) = allClass (post e r) ↔ allClass q = allClass r := by
  rw [allClass_eq, allClass_eq]
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨c, hc⟩ := pullback (f := a.toLinearMap.comp e) (g := e)
      (a.injective.comp he) he
    exact ⟨c, b, fun x ↦ hc _ _ (hab x)⟩
  · rintro ⟨a, b, hab⟩
    obtain ⟨c, hc⟩ := align e (e.comp a.toLinearMap) he (he.comp a.injective)
    exact ⟨c, b, fun x ↦ (hc (q.val x)).trans (congrArg e (hab x))⟩

private def full (s : Family d k) : AllMaps d k :=
  ⟨quad s, quad_zero s, quad_polar s⟩

/-- Die Bahnen der vollen Familien bleiben von den eingebetteten getrennt. -/
private theorem disjoint (e : Vec k →ₗ[F] Vec (k + 1)) (he : Function.Injective e)
    (s : Family d (k + 1)) (q : AllMaps d k) :
    allClass (full s) ≠ allClass (post e q) := by
  intro h
  obtain ⟨a, b, hab⟩ := (allClass_eq _ _).mp h
  have hle : AddSubgroup.closure (Set.range (quad s)) ≤
      (e.range.comap a.toLinearMap).toAddSubgroup := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨q.val (b x), (hab x).symm⟩
  rw [quad_span] at hle
  have hsurj : Function.Surjective e := by
    intro y
    obtain ⟨x, rfl⟩ := a.surjective y
    exact hle (AddSubgroup.mem_top x)
  have hd := (LinearEquiv.ofBijective e ⟨he, hsurj⟩).finrank_eq
  simp only [Vec, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  exact (Nat.ne_of_lt (Nat.lt_succ_self k)) hd

/-- Erzeugen die Werte einen echten Unterraum, so hat er Dimension höchstens k.
Wir betten ihn in den kleineren Zielraum ein und setzen die Abbildung linear fort. -/
private theorem reduce (e : Vec k →ₗ[F] Vec (k + 1)) (he : Function.Injective e)
    (q : AllMaps d (k + 1)) (hq : AddSubgroup.closure (Set.range q.val) ≠ ⊤) :
    ∃ r : AllMaps d k, allClass q = allClass (post e r) := by
  let S := AddSubgroup.toZModSubmodule 2 (AddSubgroup.closure (Set.range q.val))
  have hs : S ≠ ⊤ := by
    intro h
    apply hq
    apply (AddSubgroup.toZModSubmodule 2).injective
    rw [OrderIso.map_top]
    exact h
  have hd : Module.finrank F S ≤ Module.finrank F (Vec k) := by
    have h := Submodule.finrank_lt hs
    simp only [Vec, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h ⊢
    exact Nat.le_of_lt_succ h
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hd
  obtain ⟨g, hg⟩ := f.exists_extend
  obtain ⟨a, ha⟩ := align S.subtype (e.comp f) S.subtype_injective (he.comp hf)
  refine ⟨post g q, (allClass_eq _ _).mpr ⟨a, LinearEquiv.refl _ _, ?_⟩⟩
  intro x
  let z : S := ⟨q.val x, AddSubgroup.subset_closure ⟨x, rfl⟩⟩
  exact (ha z).trans (congrArg e (DFunLike.congr_fun hg z).symm)

private theorem decomposition (d k : ℕ) (e : Vec k →ₗ[F] Vec (k + 1))
    (he : Function.Injective e) :
    Nonempty ((FormTypes d (k + 1) ⊕ AllTypes d k) ≃ AllTypes d (k + 1)) := by
  let f : FormTypes d (k + 1) → AllTypes d (k + 1) :=
    Quotient.lift (fun s ↦ allClass (full s)) fun _ _ h ↦ Quotient.sound h
  let g : AllTypes d k → AllTypes d (k + 1) :=
    Quotient.lift (fun q ↦ allClass (post e q)) fun q r h ↦
      (post_class_iff e he q r).mpr (Quotient.sound h)
  have hinj : Function.Injective (Sum.elim f g) := by
    refine Sum.elim_injective.mpr ⟨?_, ?_, ?_⟩
    · intro u v
      refine Quotient.inductionOn₂ u v ?_
      intro s t h
      exact (formClass_eq s t).mpr ((allClass_eq (full s) (full t)).mp h)
    · intro u v
      refine Quotient.inductionOn₂ u v ?_
      intro q r h
      exact (post_class_iff e he q r).mp h
    · intro u v
      obtain ⟨s, rfl⟩ := Quotient.exists_rep u
      obtain ⟨q, rfl⟩ := Quotient.exists_rep v
      exact disjoint e he s q
  have hsurj : Function.Surjective (Sum.elim f g) := by
    intro u
    obtain ⟨q, rfl⟩ := Quotient.exists_rep u
    by_cases h : AddSubgroup.closure (Set.range q.val) = ⊤
    · obtain ⟨s, hs⟩ := quad_complete q.val q.property.1 q.property.2 h
      exact ⟨Sum.inl (formClass s), congrArg allClass (show full s = q from Subtype.ext hs)⟩
    · obtain ⟨r, hr⟩ := reduce e he q h
      exact ⟨Sum.inr (allClass r), hr.symm⟩
  exact ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩⟩

end Defect

/-- Die Zahl der vollen Bahnen ist die Differenz der Anzahlen aller
Bahnen für zwei aufeinanderfolgende Zieldimensionen. -/
theorem count_defect (d k : ℕ) :
    Nat.card (AllTypes d (k + 1)) =
      Nat.card (FormTypes d (k + 1)) + Nat.card (AllTypes d k) := by
  have hd : Module.finrank F (Vec k) ≤ Module.finrank F (Vec (k + 1)) := by
    simp only [Vec, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact Nat.le_succ k
  obtain ⟨e, he⟩ := finrank_le_iff_exists_linearMap.mp hd
  obtain ⟨E⟩ := Defect.decomposition d k e he
  rw [← Nat.card_congr E, Nat.card_sum]

end Gruppen2048.Binary
