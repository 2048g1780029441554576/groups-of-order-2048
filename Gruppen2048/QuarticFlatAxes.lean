module

public import Gruppen2048.QuarticFlatPairing

/-! Recovering the last two axes and the induced map of planes. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Point

open Third PcDouble

open scoped commutatorElement

variable {n : ℕ} {a c : Point n} {b d : Vec 2}
variable (i : a.GroupOf b ≃* c.GroupOf d) (hb : a.Spans b)

theorem in_series (j : ℕ) (u : a.GroupOf b) :
    i u ∈ series (c.GroupOf d) j ↔ u ∈ series (a.GroupOf b) j := by
  rw [← series_iso i j]
  exact ⟨fun h => by
    obtain ⟨v,hv,he⟩ := Subgroup.mem_map.mp h
    exact (i.injective he) ▸ hv,fun h => Subgroup.mem_map_of_mem i.toMonoidHom h⟩

include hb in
theorem maps_last (t : F) : i (a.elt b 0 0 t) = c.elt d 0 0 t := by
  rcases scalar_cases t with rfl|rfl
  · exact map_one i
  obtain ⟨w,z,t,he,hw,hz⟩ := c.upper_three d
    ((in_series i 3 _).mpr (a.third_axis b hb 1))
  rw [hw (by decide +kernel),hz le_rfl] at he
  rcases scalar_cases t with rfl|rfl
  · have hh := i.injective (he.trans (map_one i).symm)
    exact absurd (congrArg (fun u : a.GroupOf b => u.fst.t) hh) one_ne_zero
  exact he

include hb in
theorem maps_tail : ∃ k : F, ∀ z t, i (a.elt b 0 z t) = c.elt d 0 z (t + k*z) := by
  obtain ⟨w,z,k,he,hw,_⟩ := c.upper_two d
    ((in_series i 2 _).mpr (a.second_axis b hb 1))
  rw [hw le_rfl] at he
  rcases scalar_cases z with rfl|rfl
  · have hh := i.injective (he.trans (maps_last i hb k).symm)
    exact absurd (congrArg (fun u : a.GroupOf b => u.fst.z) hh) one_ne_zero
  refine ⟨k,fun z t => ?_⟩
  rcases scalar_cases z with rfl|rfl
  · simpa only [mul_zero,add_zero] using maps_last i hb t
  have hh := map_mul i (a.elt b 0 0 t) (a.elt b 0 1 0)
  rw [maps_last i hb,he,elt_mul,elt_mul] at hh
  simpa [plane] using hh

theorem linear_change {m : ℕ} (f : Vec m → Vec m) (ha : ∀ x y, f (x+y) = f x + f y)
    (hi : ∀ x, f x = 0 → x = 0) : ∃ g : BasisChange m, ∀ x, g x = f x := by
  obtain ⟨g,hg⟩ := Layers.linear_of_additive f ha
  have inj : Function.Injective g := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx =>
    hi x ((hg x).symm.trans (LinearMap.mem_ker.mp hx)))
  exact ⟨LinearEquiv.ofBijective g (Finite.injective_iff_bijective.mp inj),hg⟩

include hb in
theorem maps_plane (hd : c.Spans d) :
    ∃ h : BasisChange 2, h a.r = c.r ∧ ∀ w, ∃ z t, i (a.elt b w 0 0) = c.elt d (h w) z t := by
  have ex (w) : ∃ v z t, i (a.elt b w 0 0) = c.elt d v z t := by
    obtain ⟨v,z,t,e,_,_⟩ := c.upper_one d ((in_series i 1 _).mpr (a.first_all b hb w 0 0))
    exact ⟨v,z,t,e⟩
  choose f z t hf using ex
  have hm (x y) : f (x+y) = f x + f y := by
    have hh := map_mul i (a.elt b x 0 0) (a.elt b y 0 0)
    have hx : a.elt b x 0 0 * a.elt b y 0 0 = a.elt b (x+y) 0 0 * a.elt b 0 0 (a.plane x y) :=
      by simp [elt_mul,plane]
    rw [hx,map_mul,maps_last i hb,hf,hf,hf,elt_mul,elt_mul,add_zero] at hh
    exact congrArg (fun u : c.GroupOf d => u.fst.w) hh
  have hi (x) (hx : f x = 0) : x = 0 := by
    have h := hf x
    rw [hx] at h
    have hh := (in_series i 2 (a.elt b x 0 0)).mp (by rw [h]; exact c.second_all d hd _ _)
    obtain ⟨v,_,_,he,hw,_⟩ := a.upper_two b hh
    exact (congrArg (fun u : a.GroupOf b => u.fst.w) he).trans (hw le_rfl)
  obtain ⟨h,hh⟩ := linear_change f hm hi
  refine ⟨h,form_ext ?_,fun w => ⟨z w,t w,by rw [hh,hf]⟩⟩
  intro v
  obtain ⟨x,rfl⟩ := h.surjective v
  rw [form_change,hh]
  have hs := map_pow i (a.elt b x 0 0) 2
  rw [square_elt,maps_last i hb,hf,square_elt] at hs
  exact congrArg (fun u : c.GroupOf d => u.fst.t) hs

end Gruppen2048.Binary.Fourth.Flat.Point
