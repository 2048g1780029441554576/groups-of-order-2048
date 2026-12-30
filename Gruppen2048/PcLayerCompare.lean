module

public import Gruppen2048.PcFibreCover
public import Gruppen2048.PcLayerSurj

/-!
# Vergleich von Erweiterungen über einer festen Elterngruppe

Die markierten eindimensionalen Faktoren bestimmen eine Erweiterung mit
vorgegebenem Profil bis auf Isomorphie über der Elterngruppe. Schon die
Inklusion der zugehörigen Mengen normierter Masken reicht aus. Sie liefert
einen Homomorphismus in jede Koordinate eines rekonstruierenden Faserprodukts
und damit in die ganze Gruppe. Die Surjektivität über der Elterngruppe und
die gemeinsame Gruppenordnung ergeben die Bijektivität.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {G K H : Type} [Group G] [Group K] [Group H]
  {rs : Code} {xs : List H} {b : ℕ}

/-- Die Abbildung φ faktorisiert durch eine eindimensionale Erweiterung
mit Maske b und mit vorgegebener Projektion der Erzeuger. -/
def HasLine (φ : G →* H) (rs : Code) (xs : List H) (b : ℕ) : Prop :=
  ∃ (A : Type) (_ : Group A) (q : G →* A) (ψ : A →* H) (ys : List A) (z : A),
    (∀ x, ψ (q x) = φ x) ∧ Presents (liftCode rs b) (ys ++ [z]) ∧
      ys.map ψ = xs ∧ ψ z = 1

/-- Eine Faktorisierung kann mit jedem Homomorphismus über H vorverknüpft werden. -/
theorem HasLine.precomp {φ : G →* H} {χ : K →* H}
    (h : HasLine φ rs xs b) (f : K →* G) (hf : ∀ x, φ (f x) = χ x) :
    HasLine χ rs xs b := by
  obtain ⟨A,_,q,ψ,ys,z,hq,hp,hm,hz⟩ := h
  exact ⟨A,_,q.comp f,ψ,ys,z,fun x => (hq (f x)).trans (hf x),hp,hm,hz⟩

/-- Isomorphismen über H erhalten alle markierten Faktoren. -/
theorem HasLine.equiv_iff {φ : G →* H} {χ : K →* H}
    (e : K ≃* G) (he : ∀ x, φ (e x) = χ x) :
    HasLine φ rs xs b ↔ HasLine χ rs xs b := by
  constructor
  · exact fun h => h.precomp e.toMonoidHom he
  · intro h
    apply h.precomp e.symm.toMonoidHom
    intro x
    exact (he (e.symm x)).symm.trans (congrArg φ (e.apply_symm_apply x))

/-- Die Zielgruppe einer Faktorisierung darf durch jede Präsentation
mit derselben Maske und denselben projizierten Erzeugern ersetzt werden. -/
theorem HasLine.lift {χ : K →* H} {ys : List G} {z : G}
    (h : HasLine χ rs xs b) (π : G →* H)
    (hp : Presents (liftCode rs b) (ys ++ [z])) (hm : ys.map π = xs) (hz : π z = 1) :
    ∃ f : K →* G, ∀ x, π (f x) = χ x := by
  obtain ⟨A,_,q,ψ,ws,u,hq,hw,hm',hu⟩ := h
  refine ⟨(hw.lift hp.rels).comp q, fun x => ?_⟩
  obtain ⟨n,hn⟩ := hw.exists_word_eq (q x)
  rw [MonoidHom.comp_apply, ← hq x, ← hn, hw.lift_word hp.rels,
    ← word_map π, ← word_map ψ]
  simp only [List.map_append, List.map_singleton, hm, hm', hz, hu]

variable {p : List ℕ} {k : ℕ} {t : Code → ℕ → Bool} [Finite G] [Finite H]

/-- Aus der Inklusion der markierten Faktoren folgt bereits die
Faktorisierung von χ durch φ, auch ohne Profilannahmen über K. -/
theorem HasShape.layer_factorization (hg : HasShape G (p ++ [k])) (hh : HasShape H p)
    (φ : G →* H) (hφ : Function.Surjective φ) (hk : Nat.card φ.ker = 2 ^ k)
    (χ : K →* H) (hp : Presents rs xs) (hr : Ready p t rs)
    (hincl : ∀ b ∈ normalBits rs, t rs b = true → HasLine φ rs xs b → HasLine χ rs xs b) :
    ∃ f : K →* G, ∀ x, φ (f x) = χ x := by
  obtain ⟨N,hn,hNK,⟨e,he⟩,hi⟩ := hg.fibre_cover hh φ hφ hk hp hr
  let π := Fibre.familyProj φ N hNK
  have lift_coord (i : Fin k) : ∃ f : K →* (G ⧸ N i), ∀ x, π i (f x) = χ x := by
    obtain ⟨b,hb,ht,ys,z,hq,hm,hz⟩ := hi i
    have hline : HasLine φ rs xs b :=
      ⟨G ⧸ N i,_,QuotientGroup.mk' (N i),π i,ys,z,fun _ => rfl,hq,hm,hz⟩
    exact (hincl b hb ht hline).lift (π i) hq hm hz
  choose f hf using lift_coord
  let m := Fibre.lift π χ f hf
  refine ⟨e.symm.toMonoidHom.comp m, fun x => ?_⟩
  change φ (e.symm (m x)) = χ x
  rw [← he, e.apply_symm_apply]
  rfl

/-- Bei gleichem Profil und nichtleerem Elternprofil genügt die einseitige
Inklusion der zulässigen Masken für einen Isomorphismus über H. -/
theorem HasShape.layer_compare (hg : HasShape G (p ++ [k])) (hK : HasShape K (p ++ [k]))
    (hh : HasShape H p) (hpos : 0 < p.length)
    (φ : G →* H) (hφ : Function.Surjective φ) (hk : Nat.card φ.ker = 2 ^ k)
    (χ : K →* H) (hχ : Function.Surjective χ) (hp : Presents rs xs) (hr : Ready p t rs)
    (hincl : ∀ b ∈ normalBits rs, t rs b = true → HasLine φ rs xs b → HasLine χ rs xs b) :
    ∃ e : K ≃* G, ∀ x, φ (e x) = χ x := by
  obtain ⟨f,hf⟩ := hg.layer_factorization hh φ hφ hk χ hp hr hincl
  have hs : Function.Surjective (φ.comp f) := by
    rwa [show φ.comp f = χ from MonoidHom.ext hf]
  have hc : Nat.card K = Nat.card G := by
    simpa only [series_zero, Subgroup.card_top] using (hK 0).trans (hg 0).symm
  exact ⟨MulEquiv.ofBijective f (hg.layer_bijective hh hpos φ hφ hk f hs hc),hf⟩

/-- Gleichheit der Mengen zulässiger Masken charakterisiert die Isomorphie
über der fest gewählten Elterngruppe. -/
theorem HasShape.layer_compare_iff (hg : HasShape G (p ++ [k])) (hK : HasShape K (p ++ [k]))
    (hh : HasShape H p) (hpos : 0 < p.length)
    (φ : G →* H) (hφ : Function.Surjective φ) (hk : Nat.card φ.ker = 2 ^ k)
    (χ : K →* H) (hχ : Function.Surjective χ) (hp : Presents rs xs) (hr : Ready p t rs) :
    (∃ e : K ≃* G, ∀ x, φ (e x) = χ x) ↔
      ∀ b ∈ normalBits rs, t rs b = true → (HasLine φ rs xs b ↔ HasLine χ rs xs b) := by
  constructor
  · rintro ⟨e,he⟩ b _ _
    exact HasLine.equiv_iff e he
  · intro h
    exact hg.layer_compare hK hh hpos φ hφ hk χ hχ hp hr fun b hb ht => (h b hb ht).mp

end Gruppen2048.PC
