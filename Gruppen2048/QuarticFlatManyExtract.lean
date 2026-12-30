module

public import Gruppen2048.QuarticFlatManyData

/-! All scalar cocycles determine compatible quadratic forms and projected marks. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F}

theorem extract (h : a.Law j) (hn : a.Strong j) : ∃ p : Data a, Realizes p j := by
  obtain ⟨q,hq⟩ := Scalar.represent h.middle
  have hs : ∀ w, a.middleSquare j w = Scalar.value q w := hq
  have he := polar_middle h hs
  obtain ⟨n,hN⟩ := extract_marks h q he
  have ha (v) (hv : a.C v = 0) : polar q (quad a.S v) = 0 := by
    rw [he]; exact square_radical h v hv
  have hp (v w) : n (retract a v) (rad q w) = n v w := by
    rw [hN,hN,retract_id a (retract_mem _ _),rad_id q (rad_mem _ _)]
  have hm (r) (hr : polar q r = 0) (x) (hx : a.c x = 0) : a.mix j r x = n x.2 r := by
    obtain ⟨l,hl⟩ := mark (r := r) h (fun u => LinearMap.congr_fun (he ▸ hr : alternating h r = 0) u)
    rw [hN,rad_id q hr,retract_id a hx]
    exact (hl _ hx).trans (hl (0,x.2) hx).symm
  have hf : Fits a (bit q) n := by
    intro x y hx hy
    have hu := cross_axis ha hx hy
    have hh := obstruction h hx hy
    change a.mix j (quad a.S x) (0,y) = a.mix j _ (0,x) + a.middleSquare j _ at hh
    rw [hm _ (ha _ hx) (0,y) hy,hm _ hu (0,x) hx,hs] at hh
    dsimp only
    rw [bit_rad _ hu]
    exact hh
  exact ⟨⟨q,n,he.symm ▸ alternating_nonzero h hn,ha,hp,hf⟩,h,hs,hm⟩

namespace Data

variable (p : Data a)

theorem n_rad (x w) : p.n x (rad p.q w) = p.n x w := by
  rw [← p.projected x (rad p.q w),rad_id _ (rad_mem _ _),p.projected]

theorem n_flat (x w) : p.n x (flatPart p.q w) = 0 := by
  rw [flatPart,LinearMap.sub_apply,LinearMap.id_apply,map_sub,n_rad,sub_self]

theorem n_retract (x) : p.n (retract a x) = p.n x := by
  apply LinearMap.ext
  intro w
  rw [← p.n_rad (retract a x) w,p.projected]

theorem cross_mem {x y} (hx : a.C x = 0) (hy : a.C y = 0) :
    polar p.q (cross a.S x y + cross a.S y x) = 0 :=
  cross_axis p.axis hx hy

end Data

end Gruppen2048.Binary.Fourth.Flat.Base.Many
