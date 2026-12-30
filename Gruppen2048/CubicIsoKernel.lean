module

public import Gruppen2048.CubicShape

/-! Isomorphismen der dreistufigen Modelle schränken sich auf die abelschen Kerne ein.
Der Kern ist das erste Glied der charakteristischen Reihe und bleibt daher
unter jedem Gruppenisomorphismus erhalten. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r} {s s' : Family d e}

/-- Ein Isomorphismus bildet jedes Kernelement auf ein Kernelement ab. Nur für
die Quelle werden dabei Verträglichkeit und Fülle benötigt. -/
theorem iso_maps_kernel (hu : Over u s) (hf : Full L.square B)
    (a : Model u ≃* Model v) (b : M) :
    ∃ c : N, kernelElt v c = a (kernelElt u b) := by
  have hb := kernel_in_first hu hf b
  have hm := Subgroup.mem_map_of_mem a.toMonoidHom hb
  rw [series_iso a 1] at hm
  exact first_in_kernel v (a (kernelElt u b)) hm

/-- Jeder Isomorphismus der Modelle induziert einen additiven Isomorphismus
der abelschen Kerne. -/
theorem iso_kernel (hu : Over u s) (hv : Over v s')
    (hf : Full L.square B) (hf' : Full K.square C)
    (a : Model u ≃* Model v) :
    ∃ f : M ≃+ N, ∀ b, a (kernelElt u b) = kernelElt v (f b) := by
  -- Die Abbildungen in beide Richtungen entstehen durch Auswahl der Urbilder.
  choose f hf0 using iso_maps_kernel hu hf a
  choose g hg0 using iso_maps_kernel hv hf' a.symm
  have hl : ∀ b, g (f b) = b := by
    intro b
    apply kernel_inj u
    rw [hg0, hf0, MulEquiv.symm_apply_apply]
  have hr : ∀ c, f (g c) = c := by
    intro c
    apply kernel_inj v
    rw [hf0, hg0, MulEquiv.apply_symm_apply]
  -- Die Additivität folgt aus der Multiplikativität von `a`.
  have ha : ∀ b c, f (b + c) = f b + f c := by
    intro b c
    apply kernel_inj v
    rw [hf0, kernel_add u, map_mul, kernel_add v, hf0, hf0]
  exact ⟨{
    toFun := f
    invFun := g
    left_inv := hl
    right_inv := hr
    map_add' := ha }, fun b => (hf0 b).symm⟩

/-- Der auf den Kernen induzierte Isomorphismus ist eindeutig bestimmt. -/
theorem iso_kernel_unique (a : Model u ≃* Model v) {f g : M ≃+ N}
    (hf : ∀ b, a (kernelElt u b) = kernelElt v (f b))
    (hg : ∀ b, a (kernelElt u b) = kernelElt v (g b)) : f = g := by
  apply AddEquiv.ext
  intro b
  apply kernel_inj v
  exact (hf b).symm.trans (hg b)

end Gruppen2048.Binary.Third.Layers.Model
