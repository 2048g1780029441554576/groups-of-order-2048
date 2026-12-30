module

public import Gruppen2048.CubicScalar
public import Gruppen2048.CubicBilinear
public import Gruppen2048.CubicDual
public import Gruppen2048.CubicRadical
public import Gruppen2048.CubicTranslate

/-! Bestimmung des Bildes der Schnittwechsel bei eindimensionalem Ziel.
Ist der affine Raum B x = S besetzt, genügt das Verschwinden der
Quadratfunktion dort. Andernfalls entscheidet die Polarform auf dem Kern. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

theorem scalar_inside (B : Vec d →ₗ[F] Module.Dual F (Vec e)) (S : Module.Dual F (Vec e))
    (q : Vec d →ₗ[F] Module.Dual F (Vec d)) (hs : S ∈ LinearMap.range B)
    (hd : ∀ x, B x = S → q x x = 0) :
    ∃ T : Vec d →ₗ[F] Vec e, ∀ x, q x x = B x (T x) + S (T x) := by
  obtain ⟨J,hj⟩ := dual_pseudoinverse B
  by_cases hz : S = 0
  · subst S
    obtain ⟨T,hT⟩ := bilinear_quotient_of_ker B J hj q hd
    exact ⟨T,fun x => by rw [hT,LinearMap.zero_apply,add_zero]⟩
  obtain ⟨a,rfl⟩ := hs
  obtain ⟨p,hp⟩ := translate_scalar q a (hd a rfl)
  have he : ∀ y, B y = 0 → p y y = 0 := by
    intro y hy
    rw [hp]
    exact hd _ (by rw [map_add,hy,zero_add])
  obtain ⟨T,hT⟩ := bilinear_quotient_of_ker B J hj p he
  have ha : B a (T a) = 0 := by
    rw [← hT,hp,twice,map_zero]
  obtain ⟨U,hU⟩ := remove_constant B a T ha (fun h => (hz h).elim)
  refine ⟨U,fun x => ?_⟩
  rw [← hU,← hT,hp,add_assoc,twice,add_zero]

theorem scalar_outside (B : Vec d →ₗ[F] Module.Dual F (Vec e)) (S : Module.Dual F (Vec e))
    (q : Vec d →ₗ[F] Module.Dual F (Vec d)) (hs : S ∉ LinearMap.range B)
    (hp : ∀ x y, B x = 0 → B y = 0 → q x y + q y x = 0) :
    ∃ T : Vec d →ₗ[F] Vec e, ∀ x, q x x = B x (T x) + S (T x) := by
  obtain ⟨J,hj⟩ := dual_pseudoinverse B
  obtain ⟨w,hw,hsw⟩ := dual_outside B S hs
  obtain ⟨T,hT⟩ := bilinear_quotient B J q
  obtain ⟨l,hl⟩ := radial_linear B J hj q hp
  obtain ⟨U,hU⟩ := inject_radial B S w hw hsw T l
  exact ⟨U,fun x => by rw [hT,← hl,hU]⟩

theorem scalar_restriction (B : Vec d →ₗ[F] Module.Dual F (Vec e)) (S : Module.Dual F (Vec e))
    (q : Vec d →ₗ[F] Module.Dual F (Vec d)) :
    (∃ T : Vec d →ₗ[F] Vec e, ∀ x, q x x = B x (T x) + S (T x)) ↔
      (∀ x, B x = S → q x x = 0) ∧ (∀ x y, B x = 0 → B y = 0 → q x y + q y x = 0) := by
  constructor
  · rintro ⟨T,ht⟩
    constructor
    · intro x hx
      rw [ht,hx]
      exact (show ∀ z : F, z+z=0 by decide) _
    · intro x y hx hy
      have hh := ht (x+y)
      simp only [map_add,LinearMap.add_apply,hx,hy,LinearMap.zero_apply,zero_add] at hh
      have h1 := ht x
      have h2 := ht y
      rw [hx,LinearMap.zero_apply,zero_add] at h1
      rw [hy,LinearMap.zero_apply,zero_add] at h2
      rw [h1,h2] at hh
      apply add_left_cancel (a := S (T x) + S (T y))
      rw [add_zero]
      exact (show S (T x) + S (T y) + (q x y + q y x) =
        S (T x) + q y x + (q x y + S (T y)) from by abel).trans hh
  · rintro ⟨hd,hp⟩
    by_cases h : S ∈ LinearMap.range B
    · exact scalar_inside B S q h hd
    · exact scalar_outside B S q h hp

theorem restriction_iff (B : ActionData d e 1) (S : Vec e →ₗ[F] Vec 1)
    (a : Pair d → Vec 1) :
    (∃ T : Vec d →ₗ[F] Vec e, ∀ x, diag a x = B x (T x) + S (T x)) ↔
      (∀ x, B x = S → diag a x = 0) ∧
      (∀ x y, B x = 0 → B y = 0 → bil a x y + bil a y x = 0) := by
  have hh := scalar_restriction (scalarAction B) (toField.comp S) (scalarPair a)
  simp only [scalarAction_eq,scalarAction_zero] at hh
  have hd (x : Vec d) : scalarPair a x x = toField (diag a x) := rfl
  have he (x : Vec d) (w : Vec e) :
      scalarAction B x w + (toField.comp S) w = toField (B x w + S w) := (map_add toField (B x w) (S w)).symm
  have hp (x y : Vec d) : scalarPair a x y + scalarPair a y x =
      toField (bil a x y + bil a y x) := (map_add toField (bil a x y) (bil a y x)).symm
  have hz (v : Vec 1) : toField v = 0 ↔ v = 0 :=
    (map_eq_zero_iff toField toField_inj)
  simp only [he,hp,hd,toField_inj.eq_iff,hz] at hh
  exact hh

end Gruppen2048.Binary.Third
