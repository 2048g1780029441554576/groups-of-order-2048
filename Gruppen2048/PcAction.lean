module

public import Gruppen2048.PcHom
public import Mathlib.Algebra.Group.End

/-! Automorphismen zur Realisierung einer Präsentationszeile.

Eine Zeile `r` über dem Code `rs` beschreibt eine Erweiterung vom Index zwei.
Dafür wird ein Automorphismus `τ` der durch `rs` präsentierten Gruppe benötigt,
der die Erzeuger auf die Wörter `r.images` abbildet, das Element zu `r.sq`
festhält und dessen Quadrat die Konjugation mit diesem Element ist.
Alle Voraussetzungen sind reine Rechnungen mit Bitwörtern. -/

@[expose] public section

namespace Gruppen2048.PC

/-! ### Endomorphismen, deren Quadrat eine Konjugation ist -/

section Square

variable {H : Type} [Group H]

/-- Ist das Quadrat eines Endomorphismus die Konjugation mit `z`, so ist er
injektiv. -/
theorem injective_of_sq_conj {f : H →* H} {z : H}
    (h : ∀ a, f (f a) * z = z * a) : Function.Injective f := by
  intro a b hab
  have ha := h a
  rw [hab, h b] at ha
  exact (mul_left_cancel ha).symm

/-- Ist das Quadrat eines Endomorphismus die Konjugation mit `z`, so ist er
surjektiv. -/
theorem surjective_of_sq_conj {f : H →* H} {z : H}
    (h : ∀ a, f (f a) * z = z * a) : Function.Surjective f := by
  intro b
  have hb : f (f (z⁻¹ * b * z)) * z = b * z := by
    rw [h, mul_assoc, mul_inv_cancel_left]
  exact ⟨f (z⁻¹ * b * z), mul_right_cancel hb⟩

/-- Ein Endomorphismus, dessen Quadrat eine Konjugation ist, stammt von einem
Automorphismus. Endlichkeit wird nicht benötigt. -/
theorem exists_mulEquiv_of_sq_conj {f : H →* H} {z : H}
    (h : ∀ a, f (f a) * z = z * a) : ∃ τ : H ≃* H, ∀ a, τ a = f a :=
  ⟨MulEquiv.ofBijective f ⟨injective_of_sq_conj h, surjective_of_sq_conj h⟩,
    fun _ => rfl⟩

end Square

/-! ### Der Endomorphismus zu einer Bilderliste -/

/-- Gleiche Listen haben an jeder Stelle gleiche Einträge. -/
private theorem getElem_eq_of_list_eq {α : Type} {l m : List α} (h : l = m) (j : ℕ)
    (hl : j < l.length) (hm : j < m.length) : l[j]'hl = m[j]'hm := by
  subst h
  rfl

/-- Auf Bitwörtern wird der Endomorphismus durch `eval` berechnet. -/
theorem Presents.lift_images_word {H : Type} [Group H] {rs : Code} {xs : List H}
    (hp : Presents rs xs) {r : Row}
    (hr : Relations rs (r.images.map (word xs))) (n : ℕ) :
    hp.lift hr (word xs n) = word xs (eval (mul rs) r.images n) := by
  rw [hp.lift_word hr n]
  exact (Relations.word_eval hp.rels r.images n).symm

/-- Der Endomorphismus schickt den `j`-ten Erzeuger auf das `j`-te Bildwort. -/
theorem Presents.lift_images_getElem {H : Type} [Group H] {rs : Code} {xs : List H}
    (hp : Presents rs xs) {r : Row}
    (hr : Relations rs (r.images.map (word xs))) (j : ℕ)
    (hj : j < xs.length) (hji : j < r.images.length) :
    hp.lift hr (xs[j]'hj) = word xs (r.images[j]'hji) := by
  have hjm : j < (r.images.map (word xs)).length := by
    rw [List.length_map]
    exact hji
  rw [← word_single xs j hj, hp.lift_word hr,
    word_single (r.images.map (word xs)) j hjm, List.getElem_map]

/-- Die berechnete Bedingung an die Bilderliste besagt, dass das Quadrat des
Endomorphismus die Konjugation mit `word xs r.sq` ist. -/
theorem Presents.lift_images_comp {H : Type} [Group H] {rs : Code} {xs : List H}
    (hp : Presents rs xs) {r : Row}
    (hr : Relations rs (r.images.map (word xs)))
    (hi : r.images.map (fun v => mul rs (eval (mul rs) r.images v) r.sq) =
      (List.range rs.length).map (fun i => mul rs r.sq (2 ^ i))) :
    (hp.lift hr).comp (hp.lift hr) = (MulAut.conj (word xs r.sq)).toMonoidHom := by
  have hx : xs.length = rs.length := Relations.length hp.rels
  have hlen : r.images.length = rs.length := by
    have h := congrArg List.length hi
    simpa only [List.length_map, List.length_range] using h
  have hconj : ∀ b : H, (MulAut.conj (word xs r.sq)).toMonoidHom b =
      word xs r.sq * b * (word xs r.sq)⁻¹ :=
    fun b => MulAut.conj_apply (word xs r.sq) b
  apply hp.hom_ext_getElem
  intro j hj
  have hjr : j < rs.length := by omega
  have hji : j < r.images.length := by omega
  -- Der `j`-te Eintrag der berechneten Listengleichung
  have h2 : mul rs (eval (mul rs) r.images (r.images[j]'hji)) r.sq =
      mul rs r.sq (2 ^ j) := by
    have h := getElem_eq_of_list_eq hi j
      (by rw [List.length_map]; exact hji)
      (by rw [List.length_map, List.length_range]; exact hjr)
    simpa only [List.getElem_map, List.getElem_range] using h
  -- Übersetzung in die Gruppe
  have h3 : word xs (eval (mul rs) r.images (r.images[j]'hji)) * word xs r.sq =
      word xs r.sq * xs[j]'hj := by
    rw [← Relations.word_mul hp.rels
        (eval (mul rs) r.images (r.images[j]'hji)) r.sq,
      h2, Relations.word_mul hp.rels r.sq (2 ^ j), word_single xs j hj]
  rw [MonoidHom.comp_apply, hp.lift_images_getElem hr j hj hji,
    hp.lift_images_word hr, hconj, ← h3, mul_inv_cancel_right]

/-- Elementweise Fassung der Quadratbedingung. -/
theorem Presents.lift_images_sq {H : Type} [Group H] {rs : Code} {xs : List H}
    (hp : Presents rs xs) {r : Row}
    (hr : Relations rs (r.images.map (word xs)))
    (hi : r.images.map (fun v => mul rs (eval (mul rs) r.images v) r.sq) =
      (List.range rs.length).map (fun i => mul rs r.sq (2 ^ i))) (a : H) :
    hp.lift hr (hp.lift hr a) * word xs r.sq = word xs r.sq * a := by
  have hconj : (MulAut.conj (word xs r.sq)).toMonoidHom a =
      word xs r.sq * a * (word xs r.sq)⁻¹ :=
    MulAut.conj_apply (word xs r.sq) a
  have h := DFunLike.congr_fun (hp.lift_images_comp hr hi) a
  rw [MonoidHom.comp_apply, hconj] at h
  rw [h, inv_mul_cancel_right]

/-! ### Der Automorphismus zu einer Zeile -/

/-- Erfüllt eine Zeile die berechneten Verträglichkeitsbedingungen, so gibt es
den Automorphismus, der zur Realisierung der Zeile durch eine Erweiterung vom
Index zwei benötigt wird. -/
theorem Presents.action {H : Type} [Group H] {rs : Code} {xs : List H}
    (hp : Presents rs xs) (r : Row)
    (hr : Relations rs (r.images.map (word xs)))
    (hs : eval (mul rs) r.images r.sq = r.sq)
    (hi : r.images.map (fun v => mul rs (eval (mul rs) r.images v) r.sq) =
      (List.range rs.length).map (fun i => mul rs r.sq (2^i))) :
    ∃ τ : H ≃* H, (∀ a, τ (τ a) * word xs r.sq = word xs r.sq * a) ∧
      τ (word xs r.sq) = word xs r.sq ∧ xs.map τ = r.images.map (word xs) := by
  have hsq : ∀ a, hp.lift hr (hp.lift hr a) * word xs r.sq = word xs r.sq * a :=
    fun a => hp.lift_images_sq hr hi a
  obtain ⟨τ, hτ⟩ := exists_mulEquiv_of_sq_conj hsq
  refine ⟨τ, ?_, ?_, ?_⟩
  · -- Das Quadrat ist die Konjugation
    intro a
    rw [hτ, hτ]
    exact hsq a
  · -- Das Quadratelement bleibt fest
    rw [hτ, hp.lift_images_word hr, hs]
  · -- Bilder der Erzeuger
    exact Eq.trans (List.map_congr_left fun a _ => hτ a) (hp.map_lift hr)

end Gruppen2048.PC
