module

public import Gruppen2048.PcSpaceLift

/-!
# Normierung freier Spalten zu Schnitten

Eine Spaltenabbildung, die den Kern der Projektion vermeidet, liefert nach
Projektion einen injektiven und damit bijektiven Endomorphismus `s` der
letzten Schicht. Durch Vorschalten von `s⁻¹` entsteht ein Schnitt der
Projektion. Der variable Basiswechsel ist dabei durch `s⁻¹ * b * s` bestimmt,
sodass die variablen Hochhebungen genau den Paaren aus einem Basiswechsel
und einem Schnitt mit festem Basiswechsel `b` entsprechen.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Zwei variable Hochhebungen sind gleich, sobald ihre Basiswechsel und
ihre Spaltenabbildungen übereinstimmen. -/
theorem varyingLift_ext {d k : ℕ} {π : Vec d →ₗ[F] Vec k} {g : BasisChange d}
    {v w : VaryingLift π g} (hb : v.1 = w.1) (hf : v.2.val = w.2.val) : v = w := by
  obtain ⟨b, f, hf₁⟩ := v
  obtain ⟨c, e, he₁⟩ := w
  change b = c at hb
  change f = e at hf
  subst hb
  subst hf
  rfl

/-- Die Projektion einer Spaltenabbildung auf die letzte Schicht. -/
noncomputable def projectedMap {d k : ℕ} (π : Vec d →ₗ[F] Vec k)
    (f : Columns d k) : Vec k →ₗ[F] Vec k :=
  π.comp f

/-- Vermeidet die Spaltenabbildung den Kern, so ist ihre Projektion injektiv. -/
theorem projectedMap_injective {d k : ℕ} {π : Vec d →ₗ[F] Vec k}
    {f : Columns d k} (h : Avoids π.ker f) :
    Function.Injective (projectedMap π f) := by
  intro x y hxy
  have hm : f (x - y) ∈ π.ker := by
    rw [LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero]
    exact hxy
  exact sub_eq_zero.mp (h (x - y) hm)

/-- Aus Dimensionsgründen ist die Projektion dann auch surjektiv. -/
theorem projectedMap_surjective {d k : ℕ} {π : Vec d →ₗ[F] Vec k}
    {f : Columns d k} (h : Avoids π.ker f) :
    Function.Surjective (projectedMap π f) := by
  have hi := projectedMap_injective h
  first
    | exact LinearMap.injective_iff_surjective.mp hi
    | exact Finite.surjective_of_injective hi

/-- Die Projektion einer freien Spaltenabbildung als Basiswechsel. -/
noncomputable def projectedEquiv {d k : ℕ} {π : Vec d →ₗ[F] Vec k}
    {f : Columns d k} (h : Avoids π.ker f) : BasisChange k :=
  LinearEquiv.ofBijective (projectedMap π f)
    ⟨projectedMap_injective h, projectedMap_surjective h⟩

theorem projectedEquiv_apply {d k : ℕ} {π : Vec d →ₗ[F] Vec k}
    {f : Columns d k} (h : Avoids π.ker f) (x : Vec k) :
    projectedEquiv h x = π (f x) :=
  rfl

/-- Die Projektion verflechtet den variablen Basiswechsel `c` mit dem
festen Basiswechsel `b`. -/
theorem projectedEquiv_intertwines {d k : ℕ} {π : Vec d →ₗ[F] Vec k}
    {g : BasisChange d} {b c : BasisChange k} {f : Columns d k}
    (hp : ∀ x, π (g x) = b (π x)) (h : Avoids π.ker f)
    (hg : ∀ x, g (f x) = f (c x)) (x : Vec k) :
    projectedEquiv h (c x) = b (projectedEquiv h x) := by
  change π (f (c x)) = b (π (f x))
  rw [← hg x]
  exact hp (f x)

/-- Der inverse projizierte Basiswechsel verflechtet in umgekehrter
Richtung. -/
theorem projectedEquiv_symm_intertwines {d k : ℕ} {π : Vec d →ₗ[F] Vec k}
    {g : BasisChange d} {b c : BasisChange k} {f : Columns d k}
    (hp : ∀ x, π (g x) = b (π x)) (h : Avoids π.ker f)
    (hg : ∀ x, g (f x) = f (c x)) (x : Vec k) :
    c ((projectedEquiv h).symm x) = (projectedEquiv h).symm (b x) := by
  have e := projectedEquiv_intertwines hp h hg ((projectedEquiv h).symm x)
  rw [LinearEquiv.apply_symm_apply] at e
  rw [← e, LinearEquiv.symm_apply_apply]

/-- Der variable Basiswechsel ist der mit der Projektion konjugierte feste
Basiswechsel. -/
theorem projectedEquiv_conj {d k : ℕ} {π : Vec d →ₗ[F] Vec k}
    {g : BasisChange d} {b c : BasisChange k} {f : Columns d k}
    (hp : ∀ x, π (g x) = b (π x)) (h : Avoids π.ker f)
    (hg : ∀ x, g (f x) = f (c x)) :
    (projectedEquiv h)⁻¹ * b * projectedEquiv h = c := by
  apply LinearEquiv.ext
  intro x
  change (projectedEquiv h).symm (b (projectedEquiv h x)) = c x
  rw [← projectedEquiv_intertwines hp h hg x, LinearEquiv.symm_apply_apply]

/-- Nach der Normierung liegt ein Schnitt der Projektion vor. -/
theorem normalized_section {d k : ℕ} {π : Vec d →ₗ[F] Vec k}
    {f : Columns d k} (h : Avoids π.ker f) (x : Vec k) :
    π ((f.comp (projectedEquiv h).symm.toLinearMap) x) = x := by
  change projectedEquiv h ((projectedEquiv h).symm x) = x
  exact LinearEquiv.apply_symm_apply _ x

/-- Die normierte Abbildung erfüllt die Fixpunktgleichung zum festen
Basiswechsel. -/
theorem normalized_mem_ker {d k : ℕ} {π : Vec d →ₗ[F] Vec k}
    {g : BasisChange d} {b c : BasisChange k} {f : Columns d k}
    (hp : ∀ x, π (g x) = b (π x)) (h : Avoids π.ker f)
    (hg : ∀ x, g (f x) = f (c x)) :
    f.comp (projectedEquiv h).symm.toLinearMap ∈ (difference g b).ker := by
  refine (mem_difference_ker g b _).mpr fun x => ?_
  change g (f ((projectedEquiv h).symm x)) = f ((projectedEquiv h).symm (b x))
  rw [hg, projectedEquiv_symm_intertwines hp h hg x]

/-- Die Normierung einer freien Spaltenabbildung zu einem Schnitt. -/
noncomputable def normalizedLift {d k : ℕ} {π : Vec d →ₗ[F] Vec k}
    {g : BasisChange d} {b c : BasisChange k} {f : Columns d k}
    (hp : ∀ x, π (g x) = b (π x)) (h : Avoids π.ker f)
    (hg : ∀ x, g (f x) = f (c x)) : FixedLift π g b :=
  ⟨f.comp (projectedEquiv h).symm.toLinearMap,
    normalized_section h, normalized_mem_ker hp h hg⟩

/-- Ein Schnitt vermeidet auch nach einem Basiswechsel den Kern der
Projektion. -/
theorem fixedLift_comp_avoids {d k : ℕ} {π : Vec d →ₗ[F] Vec k}
    {g : BasisChange d} {b : BasisChange k} (s : BasisChange k)
    (f : FixedLift π g b) :
    Avoids π.ker (f.val.comp s.toLinearMap) := by
  intro x hx
  have h : π (f.val (s x)) = 0 := LinearMap.mem_ker.mp hx
  have hs : s x = 0 := (f.property.1 (s x)).symm.trans h
  exact s.injective (hs.trans (map_zero s).symm)

/-- Ein Basiswechsel überführt die Fixpunktgleichung in die Gleichung zum
konjugierten Basiswechsel. -/
theorem fixedLift_comp_mem_ker {d k : ℕ} {π : Vec d →ₗ[F] Vec k}
    {g : BasisChange d} {b : BasisChange k} (s : BasisChange k)
    (f : FixedLift π g b) :
    f.val.comp s.toLinearMap ∈ (difference g (s⁻¹ * b * s)).ker := by
  refine (mem_difference_ker g (s⁻¹ * b * s) _).mpr fun x => ?_
  change g (f.val (s x)) = f.val (s (s.symm (b (s x))))
  rw [LinearEquiv.apply_symm_apply]
  exact eq_on_lift f (s x)

/-- Die Umkehrabbildung: Ein Basiswechsel `s` und ein Schnitt `f` liefern
die variable Hochhebung `f ∘ s` zum Basiswechsel `s⁻¹ * b * s`. -/
noncomputable def liftBack {d k : ℕ} (π : Vec d →ₗ[F] Vec k)
    (g : BasisChange d) (b : BasisChange k)
    (p : BasisChange k × FixedLift π g b) : VaryingLift π g :=
  ⟨p.1⁻¹ * b * p.1, ⟨p.2.val.comp p.1.toLinearMap,
    fixedLift_comp_avoids p.1 p.2, fixedLift_comp_mem_ker p.1 p.2⟩⟩

/-- Die Projektion bestimmt den Basiswechsel und danach auch den Schnitt. -/
theorem liftBack_injective {d k : ℕ} (π : Vec d →ₗ[F] Vec k)
    (g : BasisChange d) (b : BasisChange k) :
    Function.Injective (liftBack π g b) := by
  rintro ⟨s, f⟩ ⟨t, e⟩ h
  have hc : f.val.comp s.toLinearMap = e.val.comp t.toLinearMap :=
    congrArg (fun v : VaryingLift π g => v.2.val) h
  have hx : ∀ x : Vec k, f.val (s x) = e.val (t x) :=
    fun x => LinearMap.congr_fun hc x
  have hst : s = t := by
    apply LinearEquiv.ext
    intro x
    have hπ : π (f.val (s x)) = π (e.val (t x)) := by rw [hx x]
    exact (f.property.1 (s x)).symm.trans (hπ.trans (e.property.1 (t x)))
  subst hst
  have hfe : f = e := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have hy := hx (s.symm x)
    rw [LinearEquiv.apply_symm_apply] at hy
    exact hy
  subst hfe
  rfl

/-- Jede variable Hochhebung entsteht aus ihrer Normierung. -/
theorem liftBack_surjective {d k : ℕ} (π : Vec d →ₗ[F] Vec k)
    (g : BasisChange d) (b : BasisChange k)
    (hp : ∀ x, π (g x) = b (π x)) :
    Function.Surjective (liftBack π g b) := by
  rintro ⟨c, f, hf, hk⟩
  have hg : ∀ x : Vec k, g (f x) = f (c x) := (mem_difference_ker g c f).mp hk
  refine ⟨(projectedEquiv hf, normalizedLift hp hf hg), varyingLift_ext ?_ ?_⟩
  · exact projectedEquiv_conj hp hf hg
  · apply LinearMap.ext
    intro x
    change f ((projectedEquiv hf).symm (projectedEquiv hf x)) = f x
    rw [LinearEquiv.symm_apply_apply]

/-- Variable Hochhebungen entsprechen genau den Paaren aus einem Basiswechsel
und einem Schnitt zum festen Basiswechsel `b`. -/
noncomputable def liftEquiv {d k : ℕ} (π : Vec d →ₗ[F] Vec k)
    (g : BasisChange d) (b : BasisChange k)
    (hp : ∀ x, π (g x) = b (π x)) :
    VaryingLift π g ≃ (BasisChange k × FixedLift π g b) :=
  (Equiv.ofBijective (liftBack π g b)
    ⟨liftBack_injective π g b, liftBack_surjective π g b hp⟩).symm

/-- Die Umkehrung der Äquivalenz ist die explizite Abbildung `liftBack`. -/
theorem liftEquiv_symm_apply {d k : ℕ} (π : Vec d →ₗ[F] Vec k)
    (g : BasisChange d) (b : BasisChange k)
    (hp : ∀ x, π (g x) = b (π x)) (p : BasisChange k × FixedLift π g b) :
    (liftEquiv π g b hp).symm p = liftBack π g b p :=
  rfl

/-- Die Anzahl der variablen Hochhebungen ist das Produkt aus der Ordnung
der Gruppe der Basiswechsel und der Anzahl der Schnitte. -/
theorem card_varyingLift {d k : ℕ} (π : Vec d →ₗ[F] Vec k)
    (g : BasisChange d) (b : BasisChange k)
    (hp : ∀ x, π (g x) = b (π x)) :
    Nat.card (VaryingLift π g) = Nat.card (BasisChange k) * liftTerm π g b :=
  (Nat.card_congr (liftEquiv π g b hp)).trans (Nat.card_prod _ _)

end Gruppen2048.Binary.Space
