module

public import Gruppen2048.QuarticFlatMixed

/-! Matching two cocycles with equal middle squares and equal marks on the radical. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e} {j k : a.Q → a.Q → F}

theorem mix_sub (r) (x : a.Q) :
    a.mix (fun u v => j u v - k u v) r x = a.mix j r x - a.mix k r x := by
  simp only [mix,skewBit]; abel

theorem mix_coboundary (f : a.Q → F) (r) (x : a.Q) : a.mix (coboundary f) r x = 0 := by
  rw [mix,skewBit,coboundary,coboundary,central (a.first _),add_comm (f x),tensor_add_self]

theorem mix_shear (h : a.Law j) (T : Vec d →ₗ[F] Vec e) (r) (x : a.Q) (hx : a.c x = 0) :
    a.mix (fun u v => j (a.shear T u) (a.shear T v)) r x =
      a.mix j r x + a.pair j r (T x.2) := by
  simp only [mix,skewBit,shear_tap]
  rw [shear_mul]
  exact skew_mul h (a.first _) hx (a.kills (a.first _))

theorem Law.shear (h : a.Law j) (T : Vec d →ₗ[F] Vec e) :
    a.Law (fun u v => j (a.shear T u) (a.shear T v)) := by
  refine ⟨fun u hu => ?_,fun u hu => ?_,fun u v w hu hv hw => ?_⟩
  · dsimp only; rw [map_one]; exact h.1 _ hu
  · dsimp only; rw [map_one]; exact h.2.1 _ hu
  · dsimp only; rw [map_mul,map_mul]; exact h.2.2 _ _ _ hu hv hw

def Matches (a : Base d e) (j k : a.Q → a.Q → F) : Prop :=
  (∀ w, a.middleSquare j w = a.middleSquare k w) ∧
  ∀ r, (∀ v, a.pair k r v = 0) → ∀ x, a.c x = 0 → a.mix j r x = a.mix k r x

theorem match_shear (h : a.Law j) (hk : a.Law k) (hm : a.Matches j k) :
    ∃ T : Vec d →ₗ[F] Vec e, ∀ r x, a.c x = 0 →
      a.mix (fun u v => j u v - k (a.shear T u) (a.shear T v)) r x = 0 := by
  obtain ⟨T,hT⟩ := remove_mixed (h.sub hk) hk
    (fun v => sub_eq_zero.mpr (hm.1 v)) (fun r hr x hx => by
      rw [mix_sub,hm.2 r (fun v => LinearMap.congr_fun hr v) x hx,sub_self])
  refine ⟨T,fun r x hx => ?_⟩
  have he := hT x hx r
  rw [mix_sub] at he
  rw [mix_sub,mix_shear hk T r x hx,← he,add_sub_cancel,sub_self]

theorem descend_mixed (h : a.Law j) (hm : ∀ w, a.middleSquare j w = 0)
    (hz : ∀ r x, a.c x = 0 → a.mix j r x = 0) :
    ∃ f : Vec d → Vec d → F, Normal f ∧ ∃ l : a.Q → F, l 1 = 0 ∧
      ∀ x y, a.c x = 0 → a.c y = 0 → j x y - f x.2 y.2 = coboundary l x y := by
  obtain ⟨k,hk⟩ := split_exists h hm
  let l := extend j k
  have hl : l 1 = 0 := (extend_middle h k 0).trans hk.1
  let z := fun x y => j x y - coboundary l x y
  have he : a.Law z := h.sub (law_coboundary hl)
  have he' (r x) (hx : a.c x = 0) : z (firstFactor a.S r) x = 0 :=
    sub_eq_zero.mpr (extend_left h hk r x hx)
  have he'' (r x) (hx : a.c x = 0) : z x (firstFactor a.S r) = 0 := by
    have hu : a.mix z r x = 0 := by
      unfold z; rw [mix_sub,hz r x hx,mix_coboundary,sub_self]
    rwa [mix,skewBit,he' r x hx,zero_add] at hu
  obtain ⟨f,hf,hu,_⟩ := residual he he' he''
  exact ⟨f,hf,l,hl,fun x y hx hy => sub_eq_of_eq_add (by
    rw [add_comm]; exact (sub_eq_iff_eq_add.mp (hu x y hx hy)))⟩

theorem match_decompose (h : a.Law j) (hk : a.Law k) (hm : a.Matches j k) :
    ∃ (T : Vec d →ₗ[F] Vec e) (f : Vec d → Vec d → F), Normal f ∧
      a.Boundary (fun x y => j x y - (k (a.shear T x) (a.shear T y) + f x.2 y.2)) := by
  obtain ⟨T,hT⟩ := match_shear h hk hm
  obtain ⟨f,hf,l,hl,he⟩ := descend_mixed (h.sub (hk.shear T)) (fun w => by
    simp only [middleSquare,shear_tap]; exact sub_eq_zero.mpr (hm.1 w)) hT
  exact ⟨T,f,hf,l,hl,fun x y hx hy => by dsimp only; rw [← sub_sub]; exact he x y hx hy⟩

end Gruppen2048.Binary.Fourth.Flat.Base
