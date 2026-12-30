module

public import Gruppen2048.FlatQuadratic

/-! Isomorphiekriterium auch für einen Wechsel der normalen Untergruppe.
Die Bilder der Schnitte dürfen in einer ganz anderen Zerlegung des
Zieles liegen. Sind die Konjugationen festgelegt, genügen die Quadrate. -/

@[expose] public section

namespace Gruppen2048.Flat

open Binary Binary.Third

variable {N G : Type} [Group N] [Group G] {d : ℕ}

structure Place (α : Vec d → MulAut N) (G : Type) [Group G] where
  i : N →* G
  s : Vec d → G
  zero : s 0 = 1
  bij : Function.Bijective (fun p : N × Vec d => i p.1 * s p.2)
  cross : ∀ x a, s x * i a = i (α x a) * s x
  closed : ∀ x y, ∃ a, s x * s y = i a * s (x+y)

variable {α : Vec d → MulAut N}

namespace Place

variable (r : Place α G)

theorem inj : Function.Injective r.i := by
  intro a b h
  have hh : (a,(0 : Vec d)) = (b,0) := r.bij.1 (congrArg (· * r.s 0) h)
  exact congrArg Prod.fst hh

noncomputable def f (x y : Vec d) : N := (r.closed x y).choose

theorem eq (x y : Vec d) : r.s x * r.s y = r.i (r.f x y) * r.s (x+y) :=
  (r.closed x y).choose_spec

noncomputable def factor : Factor α where
  f := r.f
  left x := by
    apply r.inj
    apply mul_right_cancel (b := r.s x)
    simpa [r.zero] using (r.eq 0 x).symm
  right x := by
    apply r.inj
    apply mul_right_cancel (b := r.s x)
    simpa [r.zero] using (r.eq x 0).symm
  cross x y a := by
    apply r.inj
    apply mul_right_cancel (b := r.s (x+y))
    rw [map_mul,map_mul,mul_assoc,← r.eq,← mul_assoc,← r.cross,mul_assoc,← r.cross,
      ← mul_assoc,r.eq,mul_assoc,r.cross,mul_assoc]
  assoc x y z := by
    apply r.inj
    apply mul_right_cancel (b := r.s (x+y+z))
    rw [map_mul,map_mul,mul_assoc,← r.eq,← mul_assoc,← r.eq,mul_assoc,r.eq y z,
      ← mul_assoc,r.cross,mul_assoc,r.eq,add_assoc,mul_assoc]

noncomputable def iso : r.factor.Model ≃* G where
  toEquiv := (show r.factor.Model ≃ N × Vec d from
    ⟨fun x => (x.a,x.v),fun x => ⟨x.1,x.2⟩,fun _ => rfl,fun _ => rfl⟩).trans
    (Equiv.ofBijective _ r.bij)
  map_mul' x y := by
    change r.i (x.a * α x.v y.a * r.f x.v y.v) * r.s (x.v+y.v) =
      r.i x.a * r.s x.v * (r.i y.a * r.s y.v)
    rw [map_mul,map_mul,mul_assoc,← r.eq,mul_assoc,← mul_assoc (r.i (α _ _)),← r.cross]
    simp only [mul_assoc]

end Place

namespace Factor

variable (p : Factor α)

def baseHom : N →* p.Model where
  toFun := p.base
  map_one' := rfl
  map_mul' a b := by
    apply Model.ext <;> simp [base,p.zero,p.left]

theorem lift_mul (x y : Vec d) :
    p.lift x * p.lift y = p.base (p.f x y) * p.lift (x+y) := by
  apply Model.ext <;> simp [base,lift,p.left]

theorem base_mul (a : N) (x : Vec d) : p.base a * p.lift x = (⟨a,x⟩ : p.Model) := by
  apply Model.ext <;> simp [base,lift,p.left]

def target (g : p.Model ≃* G) : Place α G where
  i := g.toMonoidHom.comp p.baseHom
  s x := g (p.lift x)
  zero := map_one g
  bij := by
    have he : (fun x : N × Vec d => (g.toMonoidHom.comp p.baseHom) x.1 * g (p.lift x.2)) =
        fun x => g ⟨x.1,x.2⟩ := by
      funext x
      change g (p.base x.1) * _ = _
      rw [← map_mul,p.base_mul]
    rw [he]
    exact g.bijective.comp (Equiv.bijective
      (show N × Vec d ≃ p.Model from ⟨fun x => ⟨x.1,x.2⟩,fun x => (x.a,x.v),fun _ => rfl,fun _ => rfl⟩))
  cross x a := by
    change g (p.lift x) * g (p.base a) = g (p.base (α x a)) * g (p.lift x)
    rw [← map_mul,← map_mul,p.transport]
  closed x y := by
    refine ⟨p.f x y,?_⟩
    change g (p.lift x) * g (p.lift y) = g (p.base _) * g (p.lift _)
    rw [← map_mul,← map_mul,p.lift_mul]

theorem iso_iff (b : Centre N) : Nonempty (p.Model ≃* G) ↔
    ∃ r : Place α G, ∀ x, r.s x * r.s x = r.i (p.f x x) := by
  constructor
  · rintro ⟨g⟩
    refine ⟨p.target g,fun x => ?_⟩
    change g (p.lift x) * g (p.lift x) = g (p.base _)
    rw [← map_mul,p.square]
  · rintro ⟨r,h⟩
    have he (x) : p.f x x = r.factor.f x x := by
      apply r.inj
      rw [← h,r.eq,Third.twice,r.zero,mul_one]
      rfl
    obtain ⟨g,_,_⟩ := p.marked r.factor b he
    exact ⟨g.trans r.iso⟩

end Factor
end Gruppen2048.Flat
