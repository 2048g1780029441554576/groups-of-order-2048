module

public import Gruppen2048.CubicRefine
public import Gruppen2048.CubicNativePolar
public import Gruppen2048.CubicAddLinear
public import Gruppen2048.CubicAffineExtend
public import Gruppen2048.CubicAddBil

/-! Wahl eines quadratischen Parameters, für den die skalaren Quadrate
auf dem affinen Raum und die Kommutatoren auf dem Kern verschwinden. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {M : Type} [AddCommGroup M] {d e h : ℕ} {L : Layers M e h}
    {B : ActionData d e h} {t : Vec d → Vec d → M} {k : M → Vec h}

def Normalized (_u : L.Law B t) (k : M → Vec h) : Prop :=
  (∀ x, B x = L.square → k (t x x) = 0) ∧
  (∀ x y, B x = 0 → B y = 0 → k (skew t x y) = 0)

theorem shift_skew (L : Layers M e h) (t : Vec d → Vec d → M) (b : Pair d → Vec h)
    (x y : Vec d) :
    skew (L.shifted t b) x y = skew t x y + L.inc (bil b x y + bil b y x) := by
  unfold skew shifted
  rw [map_add,sub_eq_add_neg,neg_add,L.neg_inc]
  abel

theorem normalizing_param (u : L.Law B t) (hk : L.Splits k) :
    ∃ b : Pair d → Vec h, Normalized (shifted_law u b) k := by
  obtain ⟨a,ha⟩ := skew_refine u hk
  let f (z : Vec d) := k (t z z) - diag a z
  have hf : f 0 = 0 := by simp [f,u.left,hk.zero,diag,bil]
  have hs : ∀ w x y, B w = L.square → B x = 0 → B y = 0 →
      f (w+x+y) + f w = f (w+x) + f (w+y) := by
    intro w x y hw hx hy
    unfold f
    rw [sub_add_sub_comm,sub_add_sub_comm,affine_second u hk w x y hw hx hy,
      diag_second,ha x y hx hy,add_sub_add_right_eq_sub]
  obtain ⟨U,hU⟩ := affine_extend B L.square f hf hs
  obtain ⟨b,hb,hp⟩ := add_linear_diag a U
  refine ⟨b,?_,?_⟩
  · intro x hx
    rw [shifted_diag,hk.add_inc _ _ (square_two u x hx),hb,hU x hx]
    unfold f
    rw [add_sub_cancel,twice]
  · intro x y hx hy
    rw [shift_skew,hk.add_inc _ _ (skew_two u x y hx hy),hp,ha x y hx hy,twice]

end Gruppen2048.Binary.Third.Layers
