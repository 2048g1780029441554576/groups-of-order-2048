module

public import Gruppen2048.CubicSkew
public import Gruppen2048.CubicRetDifference
public import Gruppen2048.CubicRetract
public import Gruppen2048.CubicPolarLift

/-! Quadratische Verfeinerung der Kommutatoren auf dem Kern der Wirkung. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {M : Type} [AddCommGroup M] {d e h : ℕ} {L : Layers M e h}
    {B : ActionData d e h} {t : Vec d → Vec d → M} {k : M → Vec h}

theorem splits_exists (L : Layers M e h) : ∃ k, L.Splits k := by
  obtain ⟨k,h0,hi,ha⟩ := L.two_retract
  exact ⟨k,⟨h0,hi,ha⟩⟩

theorem skew_refine (u : L.Law B t) (hk : L.Splits k) :
    ∃ a : Pair d → Vec h, ∀ x y, B x = 0 → B y = 0 →
      bil a x y + bil a y x = k (skew t x y) := by
  obtain ⟨J,hj⟩ := dual_pseudoinverse B
  let P := LinearMap.id - J.comp B
  have hp (x : Vec d) : B (P x) = 0 := by
    change B (x - J (B x)) = 0
    rw [map_sub,hj,sub_self]
  have he (x : Vec d) (hx : B x = 0) : P x = x := by
    change x - J (B x) = x
    rw [hx,map_zero,sub_zero]
  let b (x y : Vec d) := k (skew t (P x) (P y))
  have hd (x y : Vec d) := skew_two u (P x) (P y) (hp x) (hp y)
  have hl (x y z : Vec d) : b (x+y) z = b x z + b y z := by
    unfold b
    rw [map_add,skew_add_left u _ _ _ (hp x) (hp z),hk.add _ _ (hd x z) (hd y z)]
  have hr (x y z : Vec d) : b x (y+z) = b x y + b x z := by
    unfold b
    rw [map_add,skew_add_right u _ _ _ (hp x) (hp y) (hp z),hk.add _ _ (hd x y) (hd x z)]
  obtain ⟨a,ha⟩ := polar_lift b hl hr (fun x => by unfold b; rw [skew_self,hk.zero])
  refine ⟨a,fun x y hx hy => ?_⟩
  rw [ha]
  unfold b
  rw [he x hx,he y hy]

end Gruppen2048.Binary.Third.Layers
