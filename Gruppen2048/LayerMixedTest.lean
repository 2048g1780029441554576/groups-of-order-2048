module

public import Gruppen2048.LayerRead

/-! Eine freie quadratische Spalte auf V behebt genau den nach
Quadrat- und Kommutatorvergleich übrig gebliebenen Rest. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

theorem mixed_test (g : Pair d → Vec h) {c : Twist A.s → Twist A.s → Vec k}
    (hc : Central c) :
    (∃ p : Pair d → Vec k, Exact (fun x y =>
       c ((parent A g).π x) ((parent A g).π y) - bil p x.val.1 y.val.1)) ↔
      ∃ z : Vec h →ₗ[F] Vec k, (∀ v, c (firstFactor A.s v) (firstFactor A.s v) = z (A.S v)) ∧
        ∀ u v, c u (firstFactor A.s v) - c (firstFactor A.s v) u = z (A.B u.2 v) := by
  have ht : IsTri (0 : Cubic d k) := by constructor <;> intros <;> simp
  have hi : Inflated A.s 0 c := by
    refine ⟨⟨hc.left,hc.right⟩,fun x y z => ?_⟩
    change diff c x y z = (0 : Vec k)
    rw [diff,sub_eq_zero,sub_eq_iff_eq_add,hc.assoc]
  obtain ⟨S,B,h⟩ := hi.input ht
  have h0 : MidInput A.s (0 : Cubic d k) 0 0 0 := by
    refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,fun x y z => ?_,fun _ => rfl,fun x y => ?_⟩
    · simp [diff,multi]
    · simp
  have he := shift_pull_iff (A := A) g ht h h0
  have he0 (p : Pair d → Vec k) (x y : Layers.Model (A.law g)) :
      topAdd (s := A.s) 0 p ((parent A g).π x) ((parent A g).π y) =
        bil p x.val.1 y.val.1 := zero_add _
  simp only [he0,zero_add] at he
  rw [he]
  refine exists_congr fun z => ?_
  have hsq (v) : c (firstFactor A.s v) (firstFactor A.s v) = S v := h.sq v
  have hsk (u v) : c u (firstFactor A.s v) - c (firstFactor A.s v) u = B u.2 v := h.skew u v
  simp only [hsq,hsk]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  · rintro ⟨hs,hb⟩
    exact ⟨LinearMap.ext hs,LinearMap.ext fun x => LinearMap.ext (hb (0,x))⟩

theorem adjust_shift {G : Type} [Group G] {c u : G → G → Vec k} {b : G → Vec k}
    (he : ∀ x y, c x y = adjust u b x y) (l : G → G → Vec k) :
    Exact (fun x y => c x y - l x y) ↔ Exact (fun x y => u x y - l x y) := by
  rw [← exact_adjust (c := fun x y => u x y - l x y) b]
  apply Iff.of_eq
  apply congrArg Exact
  funext x y
  rw [he]
  simp only [adjust]
  abel

#print axioms mixed_test

end Gruppen2048.Binary.Fourth.Layer
