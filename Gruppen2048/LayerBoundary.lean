module

public import Gruppen2048.LayerInflate

/-! Der Kern der Inflation in Grad drei. Insbesondere werden keine
zusätzlichen Freiheitsgrade des Klasse-2-Quotienten vorausgesetzt. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers

variable {d e k : ℕ} (s : Family d e) (S : Vec e →ₗ[F] Vec k) (B : ActionData d e k)
    {ω : Cubic d k}

theorem output_iff (hω : IsTri ω) :
    (∃ t, (middle s).Output Multiplicative.toAdd S B (multi ω) t) ↔
      Boundary (ω + defect s S B) := by
  let L := standardLayers S
  obtain ⟨v,hv⟩ := L.above_exists s
  have law (l : Cochain d k) (x y z : Vec d) :
      L.factor v l x y + L.factor v l (x+y) z - L.factor v l x (y+z) - L.factor v l y z =
          L.inc (ω x y z + B x (cross s y z)) ↔
        delta l x y z = (ω + defect s S B) x y z := by
    rw [hv.factor_boundary,L.inj.eq_iff]
    change beta s S x y z + delta l x y z = _ ↔
      delta l x y z = ω x y z + (beta s S x y z + B x (cross s y z))
    exact ⟨fun h => (pair_move h).trans (add_left_comm _ _ _),
      fun h => by rw [h,add_left_comm (beta _ _ _ _ _),← add_assoc (beta _ _ _ _ _),twice,zero_add]⟩
  constructor
  · rintro ⟨t,ht⟩
    let f (x y : Vec d) := t (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
    have hp (x y) : L.proj (f x y) = cross s x y :=
      (ht.proj _ _).trans (middle_factor s _ _)
    obtain ⟨l,hl⟩ := L.factor_exists hv f hp
    refine ⟨l,?_⟩
    funext x y z
    apply (law l x y z).mp
    rw [hl]
    have he := ht.law (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) (Multiplicative.ofAdd z)
    rw [middle_factor] at he
    exact he
  · intro hb
    obtain ⟨l,hl,hl0,hr0⟩ := normalized_boundary (hω.add (defect_tri s S B)) hb
    let t (x y : V d) := L.factor v l x.toAdd y.toAdd
    refine ⟨t,⟨⟨?_,?_⟩,?_,?_⟩⟩
    · intro x
      change L.factor v l 0 x.toAdd = 0
      simp [Third.Layers.factor,Third.sectionLift,hl0,bitLift_zero]
    · intro x
      change L.factor v l x.toAdd 0 = 0
      simp [Third.Layers.factor,Third.sectionLift,hr0,bitLift_zero]
    · intro x y
      rw [middle_factor]
      exact hv.proj_factor l _ _
    · intro x y z
      rw [middle_factor]
      exact (law l x.toAdd y.toAdd z.toAdd).mpr (by rw [hl])

theorem inflate_iff (hω : IsTri ω) :
    (∃ c, Inflated s ω c) ↔
      ∃ (S : Vec e →ₗ[F] Vec k) (B : ActionData d e k), Boundary (ω + defect s S B) := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨S,B,hi⟩ := hc.input hω
    exact ⟨S,B,(output_iff s S B hω).mp
      ((Chart.reduces _ _ _ (fun _ _ => rfl) rfl (multi_reduced hω)).mp ⟨c,hi⟩)⟩
  · rintro ⟨S,B,hb⟩
    obtain ⟨t,ht⟩ := (output_iff s S B hω).mpr hb
    obtain ⟨c,hc⟩ := ht.raise (fun _ _ => rfl) rfl
    exact ⟨c,hc.toNormal,hc.law⟩

#print axioms fits_iff_system
#print axioms inflate_iff

end Gruppen2048.Binary.Fourth.Layer
