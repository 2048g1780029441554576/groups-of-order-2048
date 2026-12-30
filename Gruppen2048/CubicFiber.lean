module

public import Gruppen2048.CubicGraded
public import Gruppen2048.CubicShear
public import Gruppen2048.CubicAddBil
public import Gruppen2048.CubicQuadratic

/-! Die Faser bei festgehaltenen Schichten. Alle Veränderungen der höchsten
Quadratkoordinaten entstehen aus quadratischen Abbildungen. Die beiden
Freiheiten bei der Wahl der Urbilder ergeben genau die angegebenen linearen
Korrekturen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

variable {M : Type} [AddCommGroup M] {d e h : ℕ} {L : Layers M e h} {B : ActionData d e h}
    {t r : Vec d → Vec d → M} {u : L.Law B t} {v : L.Law B r} {s : Family d e}

def SameLayers (u : L.Law B t) (v : L.Law B r) (s : Family d e) : Prop :=
  ∃ f l, Witness u v s s (LinearEquiv.refl F _) (LinearEquiv.refl F _)
    (LinearEquiv.refl F _) f l

theorem SameLayers.iso (a : SameLayers u v s) (hu : Over u s) (hv : Over v s) :
    Nonempty (Model u ≃* Model v) := by
  obtain ⟨_,_,ha⟩ := a
  exact ha.iso hu hv

theorem same_layers_iff (hu : Over u s) (v : L.Law B r) :
    SameLayers u v s ↔
      ∃ (U : Vec e →ₗ[F] Vec h) (T : Vec d →ₗ[F] Vec e), ∀ x,
        t x x + L.inc (U (quad s x)) =
          L.inc (L.square (T x) + B x (T x)) + r x x := by
  constructor
  · rintro ⟨f,l,a⟩
    obtain ⟨U,hU⟩ := L.shear_exists f a.inc_eq a.proj_eq
    have hl : ∀ x y, l (x+y) = l x + l y := by
      intro x y
      have hh : cross s x y + l (x+y) = l x + l y + cross s x y := a.cross_eq x y
      rw [add_comm (l x + l y)] at hh
      exact add_left_cancel hh
    obtain ⟨T,hT⟩ := linear_of_additive l hl
    refine ⟨U,T,?_⟩
    intro x
    have hh := a.diag_eq x
    rw [hU,hu] at hh
    rw [hT]
    exact hh
  · rintro ⟨U,T,h⟩
    obtain ⟨f,hf,hi,hp⟩ := L.shear_build U
    refine ⟨f,T,⟨⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩,hi,hp,map_zero T,?_,?_⟩⟩
    · intro x y
      rw [map_add]
      exact add_comm _ _
    · intro x
      rw [hf,hu]
      exact h x

theorem diagonal_param (hu : Over u s) (hv : Over v s) :
    ∃! a : Pair d → Vec h, ∀ x, r x x = t x x + L.inc (diag a x) := by
  obtain ⟨c,hc,hl,_,ha⟩ := L.difference r t
    (fun x y => (hv x y).trans (hu x y).symm)
    (fun x => (v.left x).trans (u.left x).symm)
    (fun x => (v.right x).trans (u.right x).symm)
    (fun x y z => by rw [u.cocycle,v.cocycle,hv,hu])
  obtain ⟨a,hd,he⟩ := pair_columns c ha hl
  refine ⟨a,?_,?_⟩
  · intro x
    rw [hd,hc]; abel
  · intro b hb
    apply he
    intro x
    apply L.inj
    rw [hc,hb,add_sub_cancel_left]

theorem covers_fiber (hu : Over u s) (hv : Over v s) :
    ∃ a : Pair d → Vec h, SameLayers (shifted_law u a) v s := by
  obtain ⟨a,ha,_⟩ := diagonal_param hu hv
  refine ⟨a,(same_layers_iff (shifted_over hu a) v).mpr ⟨0,0,?_⟩⟩
  intro x
  simp only [shifted_diag,ha,LinearMap.zero_apply,map_zero,add_zero,zero_add]

theorem shifted_iff (hu : Over u s) (a b : Pair d → Vec h) :
    SameLayers (shifted_law u a) (shifted_law u b) s ↔
      ∃ (U : Vec e →ₗ[F] Vec h) (T : Vec d →ₗ[F] Vec e), ∀ x,
        diag a x + U (quad s x) = L.square (T x) + B x (T x) + diag b x := by
  rw [same_layers_iff (shifted_over hu a)]
  refine exists_congr fun U => exists_congr fun T => forall_congr' fun x => ?_
  rw [shifted_diag,shifted_diag,add_assoc,add_left_comm _ (t x x),add_right_inj,
    ← map_add,← map_add,L.inj.eq_iff]

end Gruppen2048.Binary.Third.Layers.Model
