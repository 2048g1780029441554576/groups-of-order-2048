module

public import Gruppen2048.QuarticLayers
public import Gruppen2048.QuarticCount
public import Gruppen2048.CubicOrbitCount
public import Gruppen2048.CubicMiddleMatch

/-! Der graduierte Rahmen enthält die drei unteren Schichten und die
Kopplung der vierten. Eine Abbildung auf der ersten Schicht legt alle
weiteren Basiswechsel fest. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers Third.Layers.Model

variable {d e h k : ℕ}

abbrev Frame (d e h k : ℕ) := Σ A : Datum d e h, Next A k

theorem next_ext {A : Datum d e h} {r s : Next A k}
    (ht : r.T = s.T) (hc : r.C = s.C) : r = s := by
  have hd : r.D = s.D := by
    apply tensor_quad_ext A.s
    intro x
    apply LinearMap.ext
    intro w
    rw [r.laws.second,s.laws.second,ht,hc]
  cases r
  cases s
  congr

instance finite_next (A : Datum d e h) : Finite (Next A k) := by
  let f (r : Next A k) := ((fun z => r.T z),fun x z => r.C x z)
  refine Finite.of_injective f (fun a b he => next_ext ?_ ?_)
  · exact LinearMap.ext (congrFun (congrArg Prod.fst he))
  · exact LinearMap.ext fun x => LinearMap.ext (congrFun (congrFun (congrArg Prod.snd he) x))

noncomputable def read (p : Fourth.Label d e h k) : Next p.1.1 k :=
  (Fourth.Label.reads p).choose

theorem read_spec (p : Fourth.Label d e h k) : Reads p (read p) :=
  (Fourth.Label.reads p).choose_spec

noncomputable def base (p : Fourth.Label d e h k) : Frame d e h k := ⟨p.1.1,read p⟩

/-- Nur der erste Basiswechsel wird gezählt. -/
def Link (a b : Frame d e h k) (P : First d) : Prop :=
  ∃ (Q : First e) (Z : First h) (U : V k ≃* V k),
    a.1.Admits b.1 (P,Q,Z) ∧
    (∀ z, U (Multiplicative.ofAdd (a.2.T z)) = Multiplicative.ofAdd (b.2.T (Z z))) ∧
    (∀ x z, U (Multiplicative.ofAdd (a.2.C x z)) = Multiplicative.ofAdd (b.2.C (P x) (Z z)))

variable {a b c : Frame d e h k} {P R : First d}

theorem Link.refl (a : Frame d e h k) : Link a a 1 :=
  ⟨1,1,MulEquiv.refl _,Datum.Admits.refl _,fun _ => rfl,fun _ _ => rfl⟩

theorem Link.trans (p : Link a b P) (q : Link b c R) : Link a c (R*P) := by
  obtain ⟨Q,Z,U,h,hT,hC⟩ := p
  obtain ⟨Q',Z',U',h',hT',hC'⟩ := q
  exact ⟨Q'*Q,Z'*Z,U.trans U',h.trans h',
    fun z => (congrArg U' (hT z)).trans (hT' _),
    fun x z => (congrArg U' (hC x z)).trans (hC' _ _)⟩

theorem Link.symm (p : Link a b P) : Link b a P⁻¹ := by
  obtain ⟨Q,Z,U,h,hT,hC⟩ := p
  refine ⟨Q⁻¹,Z⁻¹,U.symm,h.symm,fun z => ?_,fun x z => ?_⟩
  · apply U.injective
    rw [U.apply_symm_apply,hT]
    simp
  · apply U.injective
    rw [U.apply_symm_apply,hC]
    simp

def rel (d e h k : ℕ) : Setoid (Frame d e h k) where
  r a b := ∃ P, Link a b P
  iseqv := {
    refl := fun a => ⟨1,Link.refl a⟩
    symm := fun ⟨_,p⟩ => ⟨_,p.symm⟩
    trans := fun ⟨_,p⟩ ⟨_,q⟩ => ⟨_,p.trans q⟩ }

abbrev Bases (d e h k : ℕ) := Quotient (rel d e h k)

def key (a : Frame d e h k) : Bases d e h k := Quotient.mk _ a

theorem key_eq : key a = key b ↔ ∃ P, Link a b P := Quotient.eq

def stab (a : Frame d e h k) : Subgroup (First d) where
  carrier := {P | Link a a P}
  one_mem' := Link.refl a
  mul_mem' hp hq := Link.trans hq hp
  inv_mem' hp := Link.symm hp

instance finite_stab (a : Frame d e h k) : Finite (stab a) := by
  let := finite_basis d
  infer_instance

/-- Die Gleichungen auf einem unbenutzten Argument erzwingen auch
das Verschwinden der oberen Wirkung. -/
theorem unused (a : Frame d e h k) (x : Vec d) (hx : ∀ y, quad a.1.s (y+x) = quad a.1.s y) :
    a.2.C x = 0 := by
  have hp (y : Vec d) : cross a.1.s y x + cross a.1.s x y = 0 := by
    have hz := hx 0
    rw [zero_add,quad_zero] at hz
    have hh := hx y
    rw [motion_quad_add,hz,add_zero] at hh
    exact add_left_cancel (hh.trans (add_zero _).symm)
  have hb : a.1.B x = 0 := by
    apply tensor_quad_ext a.1.s
    intro y
    have hh := a.1.ok y x
    rw [hp,map_zero,map_zero,zero_add,zero_add] at hh
    exact hh
  have le : AddSubgroup.closure (Set.range a.1.S ∪ {z | ∃ v w, a.1.B v w = z}) ≤
      (a.2.C x).toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ (⟨w,rfl⟩ | ⟨v,w,rfl⟩)
    · change a.2.C x (a.1.S w) = 0
      rw [a.2.laws.first,hb,LinearMap.zero_apply,map_zero]
    · change a.2.C x (a.1.B v w) = 0
      have hh := a.2.laws.second (v+x) w
      rw [hx,a.2.laws.second,map_add a.1.B,hb,add_zero,map_add a.2.C,
        LinearMap.add_apply,← add_assoc] at hh
      exact add_left_cancel ((add_zero _).trans hh).symm
  rw [show AddSubgroup.closure _ = ⊤ from a.1.full] at le
  exact LinearMap.ext fun z => le (AddSubgroup.mem_top z)


theorem full_ext {S : Vec e →ₗ[F] Vec h} {B : ActionData d e h} (hf : Full S B)
    {f g : Vec h →+ Vec k} (hs : ∀ w, f (S w) = g (S w))
    (hb : ∀ x w, f (B x w) = g (B x w)) : ∀ u, f u = g u := by
  have le : AddSubgroup.closure (Set.range S ∪ {z | ∃ v w, B v w = z}) ≤ (f-g).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ (⟨w,rfl⟩ | ⟨v,w,rfl⟩)
    · exact sub_eq_zero.mpr (hs w)
    · exact sub_eq_zero.mpr (hb v w)
  rw [show AddSubgroup.closure _ = ⊤ from hf] at le
  exact fun z => sub_eq_zero.mp (le (AddSubgroup.mem_top z))

theorem lower_unique {A D : Datum d e h} {Q Q' : First e} {Z Z' : First h}
    (p : A.Admits D (P,Q,Z)) (q : A.Admits D (P,Q',Z')) : Q = Q' ∧ Z = Z' := by
  have he := middle_match_unique A.s D.s P Q Q' p.quad_eq q.quad_eq
  subst Q'
  exact ⟨rfl,LinearEquiv.ext (full_ext A.full (f := Z.toLinearMap.toAddMonoidHom)
    (g := Z'.toLinearMap.toAddMonoidHom)
    (fun w => (p.square_eq w).trans (q.square_eq w).symm)
    (fun x w => (p.action_eq x w).trans (q.action_eq x w).symm))⟩

theorem upper_unique {A : Datum d e h} {U U' : V k ≃* V k} (r : Next A k)
    (ht : ∀ z, U (Multiplicative.ofAdd (r.T z)) = U' (Multiplicative.ofAdd (r.T z)))
    (hc : ∀ x z, U (Multiplicative.ofAdd (r.C x z)) = U' (Multiplicative.ofAdd (r.C x z))) :
    U = U' := by
  let f (u : V k ≃* V k) : Vec k →+ Vec k := {
    toFun z := (u (Multiplicative.ofAdd z)).toAdd
    map_zero' := congrArg Multiplicative.toAdd (map_one u)
    map_add' x y := congrArg Multiplicative.toAdd
      (map_mul u (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)) }
  exact MulEquiv.ext fun z => Multiplicative.toAdd.injective
    (full_ext r.full (f := f U) (g := f U') (fun w => congrArg Multiplicative.toAdd (ht w))
      (fun x w => congrArg Multiplicative.toAdd (hc x w)) z.toAdd)

end Gruppen2048.Binary.Fourth.Layer
