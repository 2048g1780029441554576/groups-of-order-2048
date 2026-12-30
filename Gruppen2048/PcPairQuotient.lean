module

public import Gruppen2048.PcLayerSums

/-!
# Gemeinsamer Quotient für zwei Markierungen

Zwei Markierungen derselben Gruppe, deren Relationswerte in denselben
Koordinaten des Kerns gelesen werden, liefern nach jeder nichtleeren Auswahl
von Koordinaten Präsentationen auf ein und demselben Quotienten. Beide
Präsentationen verwenden dasselbe Element als Erzeuger der letzten Schicht.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Eine Gruppe mit zwei Markierungen, die über derselben Projektion liegen
und denselben letzten Erzeuger besitzen. -/
def PairModel {H : Type} [Group H] (rs : Code) (xs ys : List H) (a b : ℕ) : Prop :=
  ∃ (A : Type) (_ : Group A) (π : A →* H) (ws vs : List A) (z : A),
    Presents (liftCode rs a) (ws ++ [z]) ∧ ws.map π = xs ∧ π z = 1 ∧
    Presents (liftCode rs b) (vs ++ [z]) ∧ vs.map π = ys

section Marking

variable {ι : Type} {D : ι → Type} [∀ i, Group (D i)]
  {G H : Type} [Group G] [Group H] {φ : G →* H}
  {rs : Code} {xs : List H} {ws : List G}
  {e : φ.ker ≃* (∀ i, D i)} {z : ∀ i, D i} {b : ι → ℕ}

/-- Ist der Quotient nach `N` samt seinem Kernelement `v` bereits konstruiert,
so liefert jede einzelne Markierung mit lesbaren Masken eine Präsentation. -/
theorem presents_of_quotient_masks (hp : Presents rs xs) (hb : Bounded rs)
    (hm : ws.map φ = xs) (hr : readsMasks φ e z rs ws b) (t : List ι)
    {N : Subgroup G} [N.Normal] (hle : N ≤ φ.ker) {v : G ⧸ N}
    (hv : v ≠ 1) (hvc : v ∈ Subgroup.center (G ⧸ N))
    (hpair : ∀ y, QuotientGroup.lift N φ hle y = 1 ↔ y = 1 ∨ y = v)
    (hval : ∀ a : ι → Bool,
      QuotientGroup.mk' N (e.symm (fun i => if a i then z i else 1)).val =
        if bitSum a t then v else 1) :
    Presents (liftCode rs (maskSum b t)) (ws.map (QuotientGroup.mk' N) ++ [v]) := by
  refine presents_of_pads (φ := QuotientGroup.lift N φ hle) hp hb ?_ hv hvc hpair ?_
  · rw [List.map_map]
    exact hm
  · rw [← relValues_map, show relValues rs ws = _ from hr, List.map_map]
    unfold pads
    apply List.map_congr_left
    intro j _
    rw [testBit_maskSum]
    exact hval (fun i => (b i).testBit j)

end Marking

variable {ι : Type} {D : ι → Type} [∀ i, Group (D i)]
  {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {φ : G →* H}
  {rs : Code} {xs ys : List H} {ws vs : List G}
  {e : φ.ker ≃* (∀ i, D i)} {z : ∀ i, D i} {b c : ι → ℕ}

/-- Zwei Markierungen mit denselben Kernkoordinaten besitzen für jede
nichtleere Auswahl ein gemeinsames Modell mit den jeweiligen Zeilensummen. -/
theorem readsMasks.quotient_pair (hp : Presents rs xs) (hq : Presents rs ys) (hb : Bounded rs)
    (hφ : Function.Surjective φ) (hm : ws.map φ = xs) (hm' : vs.map φ = ys)
    (hc : ∀ x ∈ φ.ker, x ^ 2 = 1 ∧ x ∈ Subgroup.center G)
    (hr : readsMasks φ e z rs ws b) (hr' : readsMasks φ e z rs vs c) (hz : ∀ i, z i ≠ 1)
    (hall : ∀ i, ∀ x : D i, x = 1 ∨ x = z i)
    (t : List ι) (hn : t.Nodup) (ht : t ≠ []) :
    PairModel rs xs ys (maskSum b t) (maskSum c t) := by
  classical
  have hs : ∀ i, z i ^ 2 = 1 := by
    intro i
    rcases hall i (z i ^ 2) with h | h
    · exact h
    · exact absurd (mul_left_cancel ((sq _).symm.trans (h.trans (mul_one _).symm))) (hz i)
  obtain ⟨i, _⟩ := List.exists_mem_of_ne_nil t ht
  -- Der Charakter zur Auswahl `t` bestimmt den gemeinsamen Kern.
  obtain ⟨f, hf, hne, hpar⟩ := parity_hom z hz hall hs (z i) (hs i) (hz i) t hn ht
  let g := f.comp e.toMonoidHom
  obtain ⟨x, hx⟩ := hne
  have hxx : g (e.symm x) ≠ 1 := by
    change f (e (e.symm x)) ≠ 1
    rwa [e.apply_symm_apply]
  obtain ⟨N, hnorm, hle, hcard, v, hv, hv2, hvc, hval⟩ :=
    kernel_slice φ.ker hc g (z i) (fun y => hf (e y)) ⟨_, hxx⟩
  let ψ := QuotientGroup.lift N φ hle
  have hmem : ψ v = 1 := by
    have hh := hval (e.symm x)
    rw [ite_eq_right hxx] at hh
    rw [← hh]
    exact (e.symm x).property
  have hpair : ∀ y, ψ y = 1 ↔ y = 1 ∨ y = v := by
    obtain ⟨u, _, _, hp'⟩ := projection_pair ψ (proj_ker_card hφ hle hcard)
    rwa [((hp' v).mp hmem).resolve_left hv]
  -- Bilder der Koordinatenvektoren hängen nur von der Parität auf `t` ab.
  have hbits : ∀ a : ι → Bool,
      QuotientGroup.mk' N (e.symm (fun i => if a i then z i else 1)).val =
        if bitSum a t then v else 1 := by
    intro a
    let y : ∀ i, D i := fun i => if a i then z i else 1
    change QuotientGroup.mk' N (e.symm y).val = if bitSum a t then v else 1
    have he : g (e.symm y) = if bitSum a t then z i else 1 := by
      change f (e (e.symm y)) = _
      rw [e.apply_symm_apply]
      exact hpar a
    rw [hval, he]
    cases bitSum a t <;> simp [hz i]
  -- Beide Markierungen werden nun im selben Quotienten abgelesen.
  have hws : (ws.map (QuotientGroup.mk' N)).map ψ = xs := by
    rw [List.map_map]
    exact hm
  have hvs : (vs.map (QuotientGroup.mk' N)).map ψ = ys := by
    rw [List.map_map]
    exact hm'
  have hpw := presents_of_quotient_masks hp hb hm hr t hle hv hvc hpair hbits
  have hpv := presents_of_quotient_masks hq hb hm' hr' t hle hv hvc hpair hbits
  unfold PairModel
  exact ⟨G ⧸ N, inferInstance, ψ, ws.map (QuotientGroup.mk' N),
    vs.map (QuotientGroup.mk' N), v, hpw, hws, hmem, hpv, hvs⟩

end Gruppen2048.PC
