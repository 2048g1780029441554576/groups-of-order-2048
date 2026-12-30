module

public import Gruppen2048.LayerSlice

/-! Die dritte Scherung: Beim Aufblasen eines normierten Faktors über
eine zentrale Erweiterung verschwinden genau die durch lineare
Abbildungen aus dem Kern erzeugten Klassen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {G H : Type} [Group G] [Group H] {h k : ℕ} (D : Chart G H h)
    {c : H → H → Vec k}

theorem exact_restrict (hn : Normal c)
    {b : G → Vec k} (hb : ∀ x y, adjust (fun u v => c (D.π u) (D.π v)) b x y = 0) :
    ∃ a : Vec h →ₗ[F] Vec k, ∀ w x, b (D.j w * x) = a w + b x := by
  have he (w x) : b (D.j w * x) = b (D.j w) + b x := by
    have hh := hb (D.j w) x
    rw [adjust,D.ker,hn.left,zero_add,sub_sub,sub_eq_zero] at hh
    exact hh
  have hz : b (D.j 0) = 0 := by
    have hh := he 0 1
    rw [D.zero,one_mul] at hh
    rw [D.zero]
    exact (add_right_cancel (hh.symm.trans (zero_add _).symm))
  obtain ⟨a,ha⟩ := descend_linear (fun w => b (D.j w)) hz
    (fun u v => by rw [D.add,he])
  exact ⟨a,fun w x => by rw [ha,he]⟩

theorem exact_inflation (hn : Normal c) :
    Exact (fun x y => c (D.π x) (D.π y)) ↔
      ∃ a : Vec h →ₗ[F] Vec k, Exact (fun x y => c x y + a (D.factor x y)) := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨a,ha⟩ := exact_restrict D hn hb
    refine ⟨a,fun x => b (D.s x),fun x y => ?_⟩
    have he := hb (D.s x) (D.s y)
    have hs := D.split (D.s x * D.s y)
    rw [map_mul,D.sec,D.sec] at hs
    have hf : b (D.s x * D.s y) = a (D.factor x y) + b (D.s (x*y)) :=
      (congrArg b hs.symm).trans (ha _ _)
    rw [adjust,D.sec,D.sec,hf,← add_assoc] at he
    exact he
  · rintro ⟨a,b,hb⟩
    refine ⟨fun x => a (D.z x) + b (D.π x),fun x y => ?_⟩
    have he := hb (D.π x) (D.π y)
    rw [adjust,D.z_mul,map_mul,map_add,map_add]
    unfold adjust at he
    dsimp only at he
    exact Eq.trans (by abel) he

#print axioms exact_inflation

end Gruppen2048.Binary.Fourth.Layer
