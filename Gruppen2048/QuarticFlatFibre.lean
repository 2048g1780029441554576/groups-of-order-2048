module

public import Gruppen2048.QuarticFlatMatch

/-! Generate a fibre over fixed middle squares and radical marks by scalar quadratic corrections. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third Base

namespace Base

variable {d e : ℕ} {a : Base d e} {j k : a.Q → a.Q → F} {f : Vec d → Vec d → F}

theorem Law.add (h : a.Law j) (hk : a.Law k) : a.Law (fun x y => j x y + k x y) :=
  ⟨fun x hx => by dsimp only; rw [h.1 x hx,hk.1 x hx,zero_add],
   fun x hx => by dsimp only; rw [h.2.1 x hx,hk.2.1 x hx,zero_add],
   fun x y z hx hy hz => by
     rw [add_add_add_comm,h.2.2 x y z hx hy hz,hk.2.2 x y z hx hy hz,add_add_add_comm]⟩

theorem top_law (a : Base d e) (hf : Normal f) :
    a.Law (fun x y => f x.2 y.2) :=
  ⟨fun x _ => hf.left x.2,fun x _ => hf.right x.2,fun x y z _ _ _ => hf.assoc x.2 y.2 z.2⟩

theorem strong_top (h : a.Strong j) (hf : Normal f) :
    a.Strong (fun x y => j x y + f x.2 y.2) := by
  obtain ⟨x,hx,y,hy,he⟩ := h
  refine ⟨x,hx,y,hy,?_⟩
  dsimp only
  rw [(Frame.twist_mem_first _).mp hx,(Frame.twist_mem_first _).mp hy,hf.left,add_zero,add_zero]
  exact he

def correct (h : a.Law j) (hn : a.Strong j) (hf : Normal f) : Code d e :=
  ⟨a,fun x y => j x y + f x.2 y.2,h.add (top_law a hf),strong_top hn hf⟩

theorem matches_sheet (h : a.Law j) (hn : a.Strong j) (hk : a.Law k) (hm : a.Strong k)
    (he : a.Matches j k) : ∃ f, ∃ hf : Normal f,
      Code.sheet ⟨a,j,h,hn⟩ = Code.sheet (correct hk hm hf) := by
  obtain ⟨T,f,hf,hu⟩ := match_decompose h hk he
  exact ⟨f,hf,Code.sheet_eq.mpr (Code.compare_iff.mpr ⟨a.shear T,fun _ => rfl,fun _ => rfl,hu⟩)⟩

def adjustment (a : Base d e) (j : a.Q → a.Q → F) (T : Vec d →ₗ[F] Vec e) (x : a.Q) :=
  a.middleSquare j (T x.2) + a.mix j (T x.2) x

theorem shear_square (h : a.Law j) (T : Vec d →ₗ[F] Vec e) (x : a.Q) (hx : a.c x = 0) :
    j (a.shear T x) (a.shear T x) = j x x + a.adjustment j T x := by
  rw [shear_mul,square_shift h hx (a.first _),skew_swap,add_assoc]
  rfl

theorem correct_eq (h : a.Law j) (hn : a.Strong j) (hf : Normal f)
    {k : Vec d → Vec d → F} (hk : Normal k) :
    Code.sheet (correct h hn hf) = Code.sheet (correct h hn hk) ↔
      ∃ (T : Vec d →ₗ[F] Vec e) (L : Covec e), ∀ x : a.Q, a.c x = 0 →
        f x.2 x.2 - k x.2 x.2 = a.adjustment j T x + L (quad a.S x.2) := by
  let X := correct h hn hf
  let Y := correct h hn hk
  let P : X.a.Q ≃* Y.a.Q := MulEquiv.refl _
  have hp : Above P 1 := fun _ => rfl
  have hc : ∀ u, Y.a.c (P u) = X.a.c u := fun _ => rfl
  have hl : X.a.SplitOn (Code.difference X Y P) 0 := by
    refine ⟨rfl,fun v w => ?_⟩
    change j (firstFactor a.S v) (firstFactor a.S w) + f 0 0 -
      (j (firstFactor a.S v) (firstFactor a.S w) + k 0 0) + 0 = 0 + 0
    rw [hf.left,hk.left,sub_self]
  rw [Code.sheet_eq,Code.over_linear hp hc hl]
  refine exists_congr fun T => exists_congr fun L => forall_congr' fun x =>
    forall_congr' fun hx => ?_
  change j x x + f x.2 x.2 - (j (a.shear T x) (a.shear T x) + k x.2 x.2) =
    0 + L (quad a.S x.2) ↔ _
  rw [shear_square h T x hx,zero_add]
  constructor <;> intro he <;> linear_combination he

end Base

end Gruppen2048.Binary.Fourth.Flat
