module

public import Gruppen2048.CubicIsoKernel
public import Gruppen2048.CubicIsoPoint
public import Gruppen2048.CubicIsoLast
public import Gruppen2048.CubicIsoBuild
public import Gruppen2048.CubicIsoNec

/-! Isomorphiekriterium vor der Reduktion der Schnittwechsel. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r} {s s' : Family d e}

def Intertwines (_u : L.Law B t) (_v : K.Law C r)
    (P : Vec d ≃ₗ[F] Vec d) (f : M ≃+ N) : Prop :=
  ∀ x b, f (L.inc (B x (L.proj b))) = K.inc (C (P x) (K.proj (f b)))

def Translates (_u : L.Law B t) (_v : K.Law C r)
    (P : Vec d ≃ₗ[F] Vec d) (f : M ≃+ N) (w : Vec d → N) : Prop :=
  ∀ x y, f (t x y) + w (x+y) = w x + w y + K.inc (C (P x) (K.proj (w y))) + r (P x) (P y)

theorem iso_coordinates (hu : Over u s) (hv : Over v s')
    (hf : Full L.square B) (hf' : Full K.square C) :
    Nonempty (Model u ≃* Model v) ↔
      ∃ (P : Vec d ≃ₗ[F] Vec d) (Z : Vec h ≃ₗ[F] Vec h) (f : M ≃+ N) (w : Vec d → N),
        (∀ z, f (L.inc z) = K.inc (Z z)) ∧ w 0 = 0 ∧
        Intertwines u v P f ∧ Translates u v P f w := by
  constructor
  · rintro ⟨a⟩
    obtain ⟨f,hk⟩ := iso_kernel hu hv hf hf' a
    obtain ⟨Z,hZ⟩ := iso_last hu hv hf hf' a f hk
    obtain ⟨P,w,ha⟩ := iso_point a f hk
    exact ⟨P,Z,f,w,hZ,iso_zero a P f w ha,iso_action a P f w hk ha,
      iso_factor a P f w ha⟩
  · rintro ⟨P,_,f,w,_,_,hc,hr⟩
    obtain ⟨a,_⟩ := iso_build u v P f w hc hr
    exact ⟨a⟩

end Gruppen2048.Binary.Third.Layers.Model
