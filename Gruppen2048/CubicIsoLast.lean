module

public import Gruppen2048.CubicShape

/-! Ein Isomorphismus zweier dreistufiger Modelle, der auf den abelschen Kernen
durch `f` gegeben ist, bildet die letzte Schicht linear auf die letzte
Schicht ab. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r} {s s' : Family d e}

/-- Verträglichkeit mit den Kernen überträgt sich auf die Umkehrabbildungen. -/
theorem iso_kernel_symm (a : Model u ≃* Model v) (f : M ≃+ N)
    (hk : ∀ b, a (kernelElt u b) = kernelElt v (f b)) (b : N) :
    a.symm (kernelElt v b) = kernelElt u (f.symm b) := by
  rw [MulEquiv.symm_apply_eq, hk, f.apply_symm_apply]

/-- Das Bild eines Elements der letzten Schicht liegt in der letzten Schicht.
Hierfür genügt, dass die erste Erweiterung voll ist. -/
theorem iso_last_exists (hu : Over u s) (hv : Over v s') (hf : Full L.square B)
    (a : Model u ≃* Model v) (f : M ≃+ N)
    (hk : ∀ b, a (kernelElt u b) = kernelElt v (f b)) (z : Vec h) :
    ∃ w : Vec h, f (L.inc z) = K.inc w := by
  -- Das zweite Reihenglied wird auf das zweite Reihenglied abgebildet.
  have hm := Subgroup.mem_map_of_mem a.toMonoidHom (last_in_second hu hf z)
  rw [series_iso a 2] at hm
  obtain ⟨w, hw⟩ := second_in_last hv _ hm
  have hw' : kernelElt v (K.inc w) = a (kernelElt u (L.inc z)) := hw
  exact ⟨w, kernel_inj v ((hk (L.inc z)).symm.trans hw'.symm)⟩

/-- Der Isomorphismus der Kerne induziert einen linearen Isomorphismus der
letzten Schichten. -/
theorem iso_last (hu : Over u s) (hv : Over v s') (hf : Full L.square B)
    (hf' : Full K.square C) (a : Model u ≃* Model v) (f : M ≃+ N)
    (hk : ∀ b, a (kernelElt u b) = kernelElt v (f b)) :
    ∃ Z : Vec h ≃ₗ[F] Vec h, ∀ z, f (L.inc z) = K.inc (Z z) := by
  choose Z hZ using iso_last_exists hu hv hf a f hk
  choose W hW using iso_last_exists hv hu hf' a.symm f.symm (iso_kernel_symm a f hk)
  -- Additivität folgt aus der Injektivität der Einbettung.
  have hadd : ∀ x y, Z (x + y) = Z x + Z y := by
    intro x y
    apply K.inj
    calc
      K.inc (Z (x + y)) = f (L.inc (x + y)) := (hZ _).symm
      _ = f (L.inc x) + f (L.inc y) := by rw [map_add, map_add]
      _ = K.inc (Z x) + K.inc (Z y) := by rw [hZ x, hZ y]
      _ = K.inc (Z x + Z y) := (map_add K.inc _ _).symm
  have hzero : Z 0 = 0 := by
    apply K.inj
    rw [← hZ]
    simp only [map_zero]
  -- Über dem Körper mit zwei Elementen ist jede additive Abbildung linear.
  have hsmul : ∀ (c : F) (x : Vec h), Z (c • x) = c • Z x := by
    intro c x
    rcases scalar_cases c with hc | hc
    · simp only [hc, zero_smul, hzero]
    · simp only [hc, one_smul]
  have hleft : ∀ x, W (Z x) = x := by
    intro x
    apply L.inj
    rw [← hW, ← hZ, f.symm_apply_apply]
  have hright : ∀ y, Z (W y) = y := by
    intro y
    apply K.inj
    rw [← hZ, ← hW, f.apply_symm_apply]
  let E : Vec h ≃ₗ[F] Vec h :=
    { toFun := Z
      map_add' := hadd
      map_smul' := hsmul
      invFun := W
      left_inv := hleft
      right_inv := hright }
  exact ⟨E, fun z => hZ z⟩

/-- Fassung von `iso_last` für die Gruppenelemente der letzten Schicht. -/
theorem iso_last_elt (hu : Over u s) (hv : Over v s') (hf : Full L.square B)
    (hf' : Full K.square C) (a : Model u ≃* Model v) (f : M ≃+ N)
    (hk : ∀ b, a (kernelElt u b) = kernelElt v (f b)) :
    ∃ Z : Vec h ≃ₗ[F] Vec h, ∀ z, a (lastElt u z) = lastElt v (Z z) := by
  obtain ⟨Z, hZ⟩ := iso_last hu hv hf hf' a f hk
  exact ⟨Z, fun z => (hk (L.inc z)).trans (congrArg (kernelElt v) (hZ z))⟩

end Gruppen2048.Binary.Third.Layers.Model
