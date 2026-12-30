module

public import Gruppen2048.PcLayerCompare
public import Gruppen2048.PcMarkProject

/-!
# Isomorphie ohne feste Markierung der Elterngruppe

Die Kerne beider Projektionen sind durch die letzte Schicht bestimmt.
Ein Isomorphismus der Erweiterungen induziert daher einen Automorphismus
der Elterngruppe. Umgekehrt lässt sich jeder Wechsel zwischen zwei
Erzeugerlisten derselben Präsentation durch einen solchen Automorphismus
ausführen. Danach greift der Vergleich über der fest markierten Gruppe.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {G K H : Type} [Group G] [Group K] [Group H]
  {rs : Code} {xs ys : List H} {a : ℕ}

/-- Ein Automorphismus der Elterngruppe wirkt gleichzeitig auf die
Projektion und auf ihre vorgegebene Erzeugerliste. -/
theorem HasLine.map_parent {φ : G →* H} (h : HasLine φ rs xs a) (σ : H ≃* H) :
    HasLine (σ.toMonoidHom.comp φ) rs (xs.map σ) a := by
  obtain ⟨A,_,q,ψ,ws,z,hq,hp,hm,hz⟩ := h
  refine ⟨A,_,q,σ.toMonoidHom.comp ψ,ws,z,fun x => congrArg σ (hq x),hp,?_,?_⟩
  · rw [← hm,List.map_map]
    rfl
  · rw [MonoidHom.comp_apply,hz,map_one]

theorem HasLine.map_parent_iff {φ : G →* H} (σ : H ≃* H) :
    HasLine φ rs xs a ↔ HasLine (σ.toMonoidHom.comp φ) rs (xs.map σ) a := by
  refine ⟨fun h => h.map_parent σ,fun h => ?_⟩
  have h' := h.map_parent σ.symm
  have he : σ.symm.toMonoidHom.comp (σ.toMonoidHom.comp φ) = φ :=
    MonoidHom.ext fun x => σ.symm_apply_apply (φ x)
  rw [he] at h'
  simpa [List.map_map,Function.comp_def] using h'

/-- Transport der Masken bei einem Isomorphismus der Erweiterungen, der
über dem Automorphismus σ der Elterngruppe liegt. -/
theorem HasLine.transport {φ : G →* H} {χ : K →* H} (e : K ≃* G) (σ : H ≃* H)
    (he : ∀ x, σ (φ (e x)) = χ x) :
    HasLine φ rs xs a ↔ HasLine χ rs (xs.map σ) a :=
  (HasLine.map_parent_iff σ).trans (HasLine.equiv_iff (φ := σ.toMonoidHom.comp φ) e he)

variable {p : List ℕ} {k : ℕ} {t : Code → ℕ → Bool} [Finite G]

/-- Der Isomorphismus e steigt auf einen Automorphismus von H ab, weil er
die letzten Reihenglieder und damit die Projektionskerne identifiziert. -/
theorem HasShape.layer_parent_aut (hg : HasShape G (p ++ [k])) (hK : HasShape K (p ++ [k]))
    (hh : HasShape H p) (φ : G →* H) (hφ : Function.Surjective φ) (hkφ : Nat.card φ.ker = 2 ^ k)
    (χ : K →* H) (hχ : Function.Surjective χ) (hkχ : Nat.card χ.ker = 2 ^ k) (e : K ≃* G) :
    ∃ σ : H ≃* H, ∀ x, σ (φ (e x)) = χ x := by
  have : Finite K := Finite.of_injective _ e.injective
  have hker : (φ.comp e.toMonoidHom).ker = χ.ker := by
    rw [hK.layer_ker_eq hh χ hχ hkχ]
    ext x
    change e x ∈ φ.ker ↔ x ∈ series K p.length
    rw [hg.layer_ker_eq hh φ hφ hkφ, ← series_iso e]
    exact Subgroup.mem_map_iff_mem e.injective
  have hsurj : Function.Surjective (φ.comp e.toMonoidHom) := hφ.comp e.surjective
  exact exists_mulEquiv_of_ker_eq (φ.comp e.toMonoidHom) χ hsurj hχ hker

/-- Für die Konstruktion des Isomorphismus reicht nach einem Wechsel der
Erzeugerliste schon eine einseitige Inklusion der zulässigen Masken. -/
theorem HasShape.layer_unmarked_of_inclusion (hg : HasShape G (p ++ [k]))
    (hK : HasShape K (p ++ [k])) (hh : HasShape H p) (hpos : 0 < p.length)
    (φ : G →* H) (hφ : Function.Surjective φ) (hkφ : Nat.card φ.ker = 2 ^ k)
    (χ : K →* H) (hχ : Function.Surjective χ) (hp : Presents rs xs) (hr : Ready p t rs)
    (hy : Presents rs ys)
    (hincl : ∀ a ∈ normalBits rs, t rs a = true → HasLine φ rs xs a → HasLine χ rs ys a) :
    Nonempty (K ≃* G) := by
  have : Finite H := hp.finite
  obtain ⟨σ,he⟩ := hy.exists_mulEquiv hp
  let χ' := σ.toMonoidHom.comp χ
  have hχ' : Function.Surjective χ' := σ.surjective.comp hχ
  have hsub (a : ℕ) (ha : a ∈ normalBits rs) (ht : t rs a = true)
      (h : HasLine φ rs xs a) : HasLine χ' rs xs a := by
    have h' := (hincl a ha ht h).map_parent σ
    rw [he] at h'
    exact h'
  obtain ⟨e,_⟩ := hg.layer_compare hK hh hpos φ hφ hkφ χ' hχ' hp hr hsub
  exact ⟨e⟩

/-- Isomorphie der Erweiterungen ist äquivalent zur Gleichheit ihrer
zulässigen Masken nach freier Wahl der zweiten Erzeugerliste von H. -/
theorem HasShape.layer_unmarked_iff (hg : HasShape G (p ++ [k]))
    (hK : HasShape K (p ++ [k])) (hh : HasShape H p) (hpos : 0 < p.length)
    (φ : G →* H) (hφ : Function.Surjective φ) (hkφ : Nat.card φ.ker = 2 ^ k)
    (χ : K →* H) (hχ : Function.Surjective χ) (hkχ : Nat.card χ.ker = 2 ^ k)
    (hp : Presents rs xs) (hr : Ready p t rs) :
    Nonempty (K ≃* G) ↔ ∃ ys : List H, Presents rs ys ∧
      ∀ a ∈ normalBits rs, t rs a = true → (HasLine φ rs xs a ↔ HasLine χ rs ys a) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨σ,he⟩ := hg.layer_parent_aut hK hh φ hφ hkφ χ hχ hkχ e
    exact ⟨xs.map σ,hp.map_equiv σ,fun _ _ _ => HasLine.transport e σ he⟩
  · rintro ⟨ys,hy,h⟩
    exact hg.layer_unmarked_of_inclusion hK hh hpos φ hφ hkφ χ hχ hp hr hy
      fun a ha ht => (h a ha ht).mp

end Gruppen2048.PC
