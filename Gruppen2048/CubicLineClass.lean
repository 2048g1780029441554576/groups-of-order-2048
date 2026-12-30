module

public import Gruppen2048.CubicLineTensor

/-!
# Tensoren mit eindimensionalem Träger

Erfüllt `t : TensorFn d` das Tensorgesetz und ist `tensorSpan t` eindimensional,
so verschwindet die skalare Komponente von `t` nicht identisch. Daher gibt es
genau eine Linearform `l`, für die alle Werte von `t` Vielfache von `(l,1)` sind.

Die Bedingung `t 0 = 0` muss nicht vorausgesetzt werden: Sie folgt aus dem
Tensorgesetz an der Stelle `(0,z)` mit `p.1 z = 1`.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-- Verdopplung ist in Charakteristik zwei trivial. -/
private theorem line_double (a : F) : a + a = 0 := by
  revert a
  decide

open Module in
/-- Ein eindimensionaler Träger besitzt einen Erzeuger ungleich null, und alle
Werte des Tensors sind Vielfache davon. -/
private theorem line_generator (t : TensorFn d)
    (h1 : Module.finrank F (tensorSpan t) = 1) :
    ∃ p : Target d, p ≠ 0 ∧ p ∈ tensorSpan t ∧ ∀ x, ∃ c : F, t x = c • p := by
  have hn : tensorSpan t ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at h1
    contradiction
  obtain ⟨v,hv,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have he : Submodule.span F {v} = tensorSpan t :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
      ((finrank_span_singleton h0).trans h1.symm)
  refine ⟨v,h0,hv,fun x => ?_⟩
  have hx : t x ∈ tensorSpan t := Submodule.subset_span ⟨x,rfl⟩
  rw [← he,Submodule.mem_span_singleton] at hx
  exact ⟨hx.choose,hx.choose_spec.symm⟩

/-- Sind alle Werte Vielfache von `p` mit `p.2 = 0` und `p.1 ≠ 0`, so erzwingt
das Tensorgesetz, dass `t` verschwindet. -/
private theorem line_vanish (t : TensorFn d) (ht : tensorLaw t) (p : Target d)
    (hp : p.2 = 0) (z : Vec d) (hz : p.1 z = 1)
    (hs : ∀ x, ∃ c : F, t x = c • p) (x : Vec d) : t x = 0 := by
  choose c hc using hs
  -- Das Tensorgesetz als Gleichung für die Koeffizienten.
  have law : ∀ u v : Vec d,
      (c (u + v) - c u - c v) * p.1 u + c u * p.1 v = 0 := by
    intro u v
    have h := ht u v
    have hpol : tensorPol t u v = (c (u + v) - c u - c v) • p := by
      rw [tensorPol, hc (u + v), hc u, hc v]
      exact ((sub_smul (c (u+v)-c u) (c v) p).trans
        (congrArg (fun w : Target d => w - c v • p) (sub_smul (c (u+v)) (c u) p))).symm
    rw [hpol, hc u] at h
    simp only [Prod.smul_snd, Prod.smul_fst, LinearMap.smul_apply, smul_eq_mul,
      hp, mul_zero, zero_add] at h
    exact h
  -- Auf dem Kern von `p.1` genügt der Vergleich mit `z`.
  have hker : ∀ u : Vec d, p.1 u = 0 → c u = 0 := by
    intro u hu
    have h := law u z
    rw [hu, hz, mul_zero, zero_add, mul_one] at h
    exact h
  have hzero : c 0 = 0 := hker 0 (map_zero p.1)
  -- Außerhalb des Kerns wird das Gesetz auf der Diagonalen benutzt.
  have hone : ∀ u : Vec d, p.1 u = 1 → c u = 0 := by
    intro u hu
    have huu : u + u = 0 := by
      funext i
      exact line_double (u i)
    have h := law u u
    rw [huu, hzero, hu, mul_one, mul_one, sub_add_cancel, zero_sub,
      neg_eq_zero] at h
    exact h
  have hx : c x = 0 := by
    rcases scalar_cases (p.1 x) with h | h
    · exact hker x h
    · exact hone x h
  rw [hc x, hx, zero_smul]

/-- Bei eindimensionalem Träger verschwindet die skalare Komponente nicht
identisch. -/
theorem tensor_line_snd (t : TensorFn d) (ht : tensorLaw t)
    (h1 : Module.finrank F (tensorSpan t) = 1) : ∃ x, (t x).2 ≠ 0 := by
  obtain ⟨p, hp, hmem, hs⟩ := line_generator t h1
  by_contra hcon
  have hall : ∀ x, (t x).2 = 0 := fun x =>
    Classical.byContradiction fun hx => hcon ⟨x, hx⟩
  -- Mit allen Werten liegt auch der Erzeuger im Kern der zweiten Projektion.
  have hp2 : p.2 = 0 := by
    have hle : tensorSpan t ≤ LinearMap.ker (LinearMap.snd F (Covec d) F) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (hall x)
    exact LinearMap.mem_ker.mp (hle hmem)
  have hp1 : p.1 ≠ 0 := fun h => hp (Prod.ext h hp2)
  have hex : ∃ z, p.1 z = 1 := by
    by_contra hn
    apply hp1
    apply LinearMap.ext
    intro z
    rcases scalar_cases (p.1 z) with h | h
    · exact h
    · exact (hn ⟨z, h⟩).elim
  obtain ⟨z, hz⟩ := hex
  -- Der Tensor wäre null, im Widerspruch zum Erzeuger ungleich null.
  have hbot : tensorSpan t ≤ ⊥ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact (Submodule.mem_bot F).mpr (line_vanish t ht p hp2 z hz hs x)
  exact hp ((Submodule.mem_bot F).mp (hbot hmem))

/-- Bei eindimensionalem Träger ist die erste Komponente das Produkt der
skalaren Komponente mit einer festen Linearform. -/
theorem tensor_line_leg (t : TensorFn d) (ht : tensorLaw t)
    (h1 : Module.finrank F (tensorSpan t) = 1) :
    ∃ l : Covec d, ∀ x, (t x).1 = (t x).2 • l := by
  obtain ⟨p, _, _, hs⟩ := line_generator t h1
  obtain ⟨z, hz⟩ := tensor_line_snd t ht h1
  have hp2 : p.2 = 1 := by
    rcases scalar_cases p.2 with h | h
    · obtain ⟨c, hc⟩ := hs z
      refine (hz ?_).elim
      rw [hc, Prod.smul_snd, h, smul_zero]
    · exact h
  refine ⟨p.1, fun x => ?_⟩
  obtain ⟨c, hc⟩ := hs x
  rw [hc, Prod.smul_fst, Prod.smul_snd, hp2, smul_eq_mul, mul_one]

/-- Dieselbe Aussage als Gleichung im Zielraum, passend zu `lineTensor`. -/
theorem tensor_line_form (t : TensorFn d) (ht : tensorLaw t)
    (h1 : Module.finrank F (tensorSpan t) = 1) :
    ∃ l : Covec d, ∀ x, t x = (t x).2 • ((l,1) : Target d) := by
  obtain ⟨l, hl⟩ := tensor_line_leg t ht h1
  exact ⟨l, fun x => Prod.ext (hl x) (mul_one (t x).2).symm⟩

/-- Die Linearform ist durch den Tensor eindeutig bestimmt. -/
theorem tensor_line_unique (t : TensorFn d) (ht : tensorLaw t)
    (h1 : Module.finrank F (tensorSpan t) = 1) (l m : Covec d)
    (hl : ∀ x, (t x).1 = (t x).2 • l) (hm : ∀ x, (t x).1 = (t x).2 • m) :
    l = m := by
  obtain ⟨z, hz⟩ := tensor_line_snd t ht h1
  have h : (t z).2 = 1 := (scalar_cases (t z).2).resolve_left hz
  have he : (t z).2 • l = (t z).2 • m := (hl z).symm.trans (hm z)
  rw [h, one_smul, one_smul] at he
  exact he

end Gruppen2048.Binary.Third
