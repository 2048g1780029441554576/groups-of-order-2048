module

public import Gruppen2048.LayerSparse

/-! Ein konkretes System auf H muss die von Datum.start gewählte
Sektion nicht kennen. Ein Wechsel der ZU-Sektion bringt es in die
vorgegebene Normalisierung. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

abbrev HFun (A : Datum d e h) (M : Type) := Twist A.s → Twist A.s → M

def projected (r : Next A k) (t : HFun A (Third.Carrier r.T)) (u v : Twist A.s) :=
  carrierProj r.T (t u v)

structure Seed (r : Next A k) where
  t : HFun A (Third.Carrier r.T)
  norm : Normal t
  lower : MidInput A.s (0 : Cubic d h) A.S A.B (projected r t)
  law : ∀ x y z, diff t x y z = carrierInc r.T (r.C x.2 (projected r t y z))

theorem factor_mid (A : Datum d e h) (g : Pair d → Vec h) :
    MidInput A.s (0 : Cubic d h) A.S A.B (parent A g).factor :=
  ⟨(parent A g).norm_factor,(parent A g).factor_assoc,parent_square A g,parent_skew A g⟩

namespace Seed

variable (s : Seed r)

theorem align :
    ∃ (g : Pair d → Vec h) (b : Twist A.s → Vec h), b 1 = 0 ∧
      ∀ x y, projected r s.t x y + b (x*y) - b x - b y = (parent A g).factor x y := by
  have ht : IsTri (0 : Cubic d h) := by constructor <;> intros <;> simp
  obtain ⟨g,b,hb⟩ := mid_unique ht s.lower (factor_mid A 0)
  have he (x y) : projected r s.t x y + b (x*y) - b x - b y = (parent A g).factor x y := by
    have hh := hb x y
    have hf := factor_shift (0 : Pair d → Vec h) A g x y
    rw [zero_add] at hf
    rw [hf]
    simp only [adjust,topAdd] at hh
    rw [← sub_eq_zero]
    exact Eq.trans (by unfold first; abel) hh
  refine ⟨g,b,?_,he⟩
  have hh := he 1 1
  rw [s.lower.left,(parent A g).norm_factor.left,one_mul,zero_add,sub_self,zero_sub,
    neg_eq_zero] at hh
  exact hh

def rewrite (r : Next A k) (t : HFun A (Third.Carrier r.T))
    (l : Twist A.s → Third.Carrier r.T) (x y : Twist A.s) :=
  t x y + l (x*y) - l x - l y - carrierInc r.T (r.C x.2 (carrierProj r.T (l y)))

theorem corrected (g : Pair d → Vec h) (l : Twist A.s → Third.Carrier r.T)
    (h0 : l 1 = 0) (hl : ∀ x y, projected r s.t x y + carrierProj r.T (l (x*y)) -
      carrierProj r.T (l x) - carrierProj r.T (l y) = (parent A g).factor x y) :
    System r g (rewrite r s.t l) := by
  have hz : (1 : Twist A.s).2 = 0 := rfl
  refine ⟨⟨fun x => by simp [rewrite,s.norm.left,h0,hz],
    fun x => by simp [rewrite,s.norm.right,h0]⟩,fun x y => ?_,fun x y z => ?_⟩
  · rw [rewrite,map_sub,map_sub,map_sub,map_add,
      show ∀ u, carrierProj r.T (carrierInc r.T u) = 0 from (standardLayers r.T).proj_inc,sub_zero]
    exact hl x y
  · have hs := s.law x y z
    unfold diff at hs
    have he : (x*y).2 = x.2+y.2 := rfl
    rw [← hl]
    simp only [diff,rewrite,he,map_add,map_sub,LinearMap.add_apply,mul_assoc,first,Pi.zero_apply,zero_add]
    rw [sub_sub,sub_eq_iff_eq_add] at hs
    rw [eq_sub_of_add_eq' hs]
    abel

theorem normalized :
    ∃ (o : Start r) (l : Twist A.s → Third.Carrier r.T), l 1 = 0 ∧ o.t = rewrite r s.t l := by
  obtain ⟨g,b,h0,hb⟩ := s.align
  let l := fun x => carrierPair r.T (b x) 0
  have hz : l 1 = 0 := by unfold l; rw [h0]; rfl
  exact ⟨⟨g,_,s.corrected g l hz hb⟩,l,hz,rfl⟩

noncomputable def start := s.normalized.choose

#print axioms start

end Seed
end Gruppen2048.Binary.Fourth.Layer
