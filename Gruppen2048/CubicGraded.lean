module

public import Gruppen2048.CubicIsoDiag
public import Gruppen2048.CubicQuotient

/-! Isomorphismen der drei Schichten und ihre Hebung. Die letzte
unbeschränkte Korrektur des Schnitts ist hier bereits eliminiert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r} {s s' : Family d e}

structure Graded (_u : L.Law B t) (_v : K.Law C r) (s s' : Family d e)
    (P : Vec d ≃ₗ[F] Vec d) (Q : Vec e ≃ₗ[F] Vec e) (Z : Vec h ≃ₗ[F] Vec h) : Prop where
  quad_eq : ∀ x, Q (quad s x) = quad s' (P x)
  square_eq : ∀ b, Z (L.square b) = K.square (Q b)
  action_eq : ∀ x b, Z (B x b) = C (P x) (Q b)

structure Witness (u : L.Law B t) (v : K.Law C r) (s s' : Family d e)
    (P : Vec d ≃ₗ[F] Vec d) (Q : Vec e ≃ₗ[F] Vec e) (Z : Vec h ≃ₗ[F] Vec h)
    (f : M ≃+ N) (l : Vec d → Vec e) : Prop extends Graded u v s s' P Q Z where
  inc_eq : ∀ z, f (L.inc z) = K.inc (Z z)
  proj_eq : ∀ b, K.proj (f b) = Q (L.proj b)
  zero : l 0 = 0
  cross_eq : ∀ x y, Q (cross s x y) + l (x+y) = l x + l y + cross s' (P x) (P y)
  diag_eq : ∀ x, f (t x x) = K.inc (K.square (l x) + C (P x) (l x)) + r (P x) (P x)

variable {P : Vec d ≃ₗ[F] Vec d} {Q : Vec e ≃ₗ[F] Vec e} {Z : Vec h ≃ₗ[F] Vec h}
    {f : M ≃+ N} {l : Vec d → Vec e}

theorem Witness.intertwines (a : Witness u v s s' P Q Z f l) : Intertwines u v P f := by
  intro x b
  rw [a.inc_eq,a.proj_eq,a.action_eq]

theorem normalized_lift (K : Layers N e h) (l : Vec d → Vec e) (h0 : l 0 = 0) :
    ∃ w : Vec d → N, w 0 = 0 ∧ ∀ x, K.proj (w x) = l x := by
  classical
  choose g hg using K.surj
  refine ⟨fun x => if x = 0 then 0 else g (l x),by simp,?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx,h0]
  · simp [hx,hg]

theorem Witness.iso (a : Witness u v s s' P Q Z f l) (hu : Over u s) (hv : Over v s') :
    Nonempty (Model u ≃* Model v) := by
  obtain ⟨w,h0,hw⟩ := normalized_lift K l a.zero
  apply iso_of_diagonal u v P f w h0 a.intertwines
  · intro x y
    rw [a.proj_eq,hu,proj_adjusted,hw,hw,hw,hv,eq_sub_iff_add_eq]
    exact a.cross_eq x y
  · intro x
    rw [adjusted_diag K C r P w h0,hw,a.diag_eq]

theorem witness_of_coordinates (hu : Over u s) (hv : Over v s') {w : Vec d → N}
    (hi : ∀ z, f (L.inc z) = K.inc (Z z)) (h0 : w 0 = 0)
    (hc : Intertwines u v P f) (hr : Translates u v P f w) :
    ∃ Q : Vec e ≃ₗ[F] Vec e, Witness u v s s' P Q Z f (fun x => K.proj (w x)) := by
  obtain ⟨Q,hp,hs⟩ := L.quotient_equiv K f Z hi
  have he := (translates_iff_adjusted u v P f w).mp hr
  have hx : ∀ x y, Q (cross s x y) + K.proj (w (x+y)) =
      K.proj (w x) + K.proj (w y) + cross s' (P x) (P y) := by
    intro x y
    have hh := congrArg K.proj (he x y)
    rw [hp,hu,proj_adjusted,hv,eq_sub_iff_add_eq] at hh
    exact hh
  refine ⟨Q,⟨⟨?_,hs,?_⟩,hi,hp,?_,hx,?_⟩⟩
  · intro x
    have hh := hx x x
    rw [twice x,h0,map_zero,add_zero,twice,zero_add] at hh
    exact hh
  · intro x b
    obtain ⟨a,rfl⟩ := L.surj b
    have hh := hc x a
    rw [hi,hp] at hh
    exact K.inj hh
  · simp only [h0,map_zero]
  · intro x
    exact (he x x).trans (K.adjusted_diag C r P w h0 x)

theorem iso_iff_witness (hu : Over u s) (hv : Over v s')
    (hf : Full L.square B) (hf' : Full K.square C) :
    Nonempty (Model u ≃* Model v) ↔
      ∃ P Q Z f l, Witness u v s s' P Q Z f l := by
  constructor
  · intro ha
    obtain ⟨P,Z,f,w,hi,h0,hc,hr⟩ := (iso_coordinates hu hv hf hf').mp ha
    obtain ⟨Q,hQ⟩ := witness_of_coordinates hu hv hi h0 hc hr
    exact ⟨P,Q,Z,f,_,hQ⟩
  · rintro ⟨_,_,_,_,_,a⟩
    exact a.iso hu hv

end Gruppen2048.Binary.Third.Layers.Model
