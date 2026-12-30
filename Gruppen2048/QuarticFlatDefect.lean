module

public import Gruppen2048.QuarticFlatStable

/-! A correction for the radical coordinate that leaves the scalar diagonal unchanged. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third

variable {d e : ℕ} {a : Base d e} {b : Pattern a} {g : BasisChange d}
    {B : BasisChange e} {L : Covec e}

def Compensates (b : Pattern a) (g : BasisChange d) (f : Vec d → Vec d → F)
    (t : Vec d → F) : Prop :=
  t 0 = 0 ∧ (∀ v, a.C v = 0 → (b.c b.r b.r + b.n v) * t v = 0) ∧
  ∀ v w, a.C v = 0 → a.C w = 0 → f v w + t (v+w) = t v + t w + f (g v) (g w)

theorem Stable.free_comp (s : b.Stable g B) (L : Covec e) (hs : b.c b.r b.r = 0)
    (hn : ∀ v, a.C v = 0 → b.n v = 0) :
    ∃ t, b.Compensates g (fun v w => L (cross a.S v w)) t := by
  obtain ⟨p,hp,he⟩ := a.proj_exists
  have hh (u : Vec d →ₗ[F] Vec d) : Normal (fun v w => L (cross a.S (u v) (u w))) :=
    normal_bil (fun x y z => by rw [map_add,cross_split_left,map_add])
      (fun x y z => by rw [map_add,cross_split_right,map_add])
  obtain ⟨t,h0,ht⟩ := (hh p).split (hh (g.toLinearMap.comp p))
    (fun v => congrArg L (s.row _ (hp v)).symm)
  refine ⟨t,h0,fun v hv => by rw [hs,hn _ hv,zero_add,zero_mul],fun v w hv hw => ?_⟩
  have hu := ht v w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,he _ hv,he _ hw] at hu
  exact hu

theorem Stable.delta (s : b.Stable g B) {m : Covec d}
    (hm : ∀ v, a.C v = 0 → L (quad a.S v) = m v * m v + b.n v * m v) :
    ∃ z : F, ∀ v, a.C v = 0 → m (g v) = m v + z * b.n v := by
  have h0 (v) (hv : a.C v = 0) (hn : b.n v = 0) : m (g v) = m v := by
    have hh := hm (g v) ((s.char v).trans hv)
    rw [s.row _ hv,hm _ hv,s.mark _ hv,hn,zero_mul,zero_mul,add_zero,add_zero,
      Single.scalar_square,Single.scalar_square] at hh
    exact hh.symm
  by_cases h : ∃ w, a.C w = 0 ∧ b.n w = 1
  · obtain ⟨w,hw,hn⟩ := h
    refine ⟨m (g w) - m w,fun v hv => ?_⟩
    rcases scalar_cases (b.n v) with h'|h'
    · rw [h',mul_zero,add_zero,h0 _ hv h']
    have hh := h0 (v+w) (by rw [map_add,hv,hw,zero_add]) (by rw [map_add,h',hn,tensor_add_self])
    rw [map_add,map_add,map_add] at hh
    rw [h',mul_one]
    linear_combination hh - tensor_add_self (m (g w)) + tensor_add_self (m w)
  refine ⟨0,fun v hv => ?_⟩
  rw [zero_mul,add_zero]
  exact h0 _ hv ((scalar_cases _).resolve_right (fun hn => h ⟨v,hv,hn⟩))

theorem Stable.small_comp (s : b.Stable g B) {m : Covec d} (hs : b.c b.r b.r = 1)
    (hm : ∀ v, a.C v = 0 → L (quad a.S v) = m v * m v + b.n v * m v) :
    ∃ t, b.Compensates g (smallRow m b.n) t := by
  obtain ⟨z,hz⟩ := s.delta hm
  refine ⟨fun v => z * m v * b.n v,by simp,fun v hv => ?_,fun v w hv hw => ?_⟩
  · rcases scalar_cases (b.n v) with h|h <;> simp [h,hs,tensor_add_self]
  · have hh : ∀ i j k l z : F,
        (i+j)*k+z*(i+k)*(j+l) = z*i*j+z*k*l+(i+z*j+j)*(k+z*l) := by decide +kernel
    simp only [smallRow,map_add,hz _ hv,hz _ hw,s.mark _ hv]
    exact hh _ _ _ _ _

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
