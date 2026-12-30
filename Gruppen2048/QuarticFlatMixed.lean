module

public import Gruppen2048.QuarticFlatCompare
public import Gruppen2048.CubicAffineExtend

/-! Eliminate all mixed commutator differences detected by the alternating form. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e} {j k : a.Q → a.Q → F}

def middleSquare (a : Base d e) (j : a.Q → a.Q → F) (w : Vec e) :=
  j (firstFactor a.S w) (firstFactor a.S w)

def mix (a : Base d e) (j : a.Q → a.Q → F) (w : Vec e) (x : a.Q) :=
  skewBit j (firstFactor a.S w) x

theorem mix_add (h : a.Law j) (u v) {x : a.Q} (hx : a.c x = 0) :
    a.mix j (u+v) x = a.mix j u x + a.mix j v x := by
  let y := firstFactor a.S u
  let z := firstFactor a.S v
  have hy := a.kills (a.first u)
  have hz := a.kills (a.first v)
  have h1 := h.2.2 y z x hy hz hx
  have h2 := h.2.2 y x z hy hx hz
  have h3 := h.2.2 x y z hx hy hz
  rw [central (a.first v) x] at h2
  rw [central (a.first u) x] at h3
  rw [mix,a.tap_add]
  unfold mix skewBit
  dsimp only [y,z] at h1 h2 h3
  linear_combination (norm := ring_nf) h1 + h2 - h3
  simp [show (2 : F) = 0 by decide +kernel]

theorem pair_middleSquare (h : a.Law j) (u v) :
    a.middleSquare j (u+v) = a.middleSquare j u + a.middleSquare j v + a.pair j u v := by
  unfold middleSquare
  rw [a.tap_add,square_on_middle h (a.first u) (a.first v)]
  rfl

theorem pair_zero (h : a.Law j) (he : ∀ v, a.middleSquare j v = 0) (u v) :
    a.pair j u v = 0 := by
  have hh := pair_middleSquare h u v
  rw [he,he,he,zero_add,zero_add] at hh
  exact hh.symm

theorem linear_mixed (h : a.Law j) (he : ∀ v, a.middleSquare j v = 0) :
    ∃ B : Vec d →ₗ[F] Covec e, ∀ x, a.c x = 0 → ∀ r, B x.2 r = a.mix j r x := by
  obtain ⟨p,hp,hid⟩ := a.proj_exists
  let f (v : Vec d) : Covec e :=
    lineAdditive (fun r => a.mix j r (0,p v)) (fun u w => mix_add h u w (hp v))
  choose n hn using fun r => mark (r := r) h (pair_zero h he r)
  have hf (v r) : f v r = n r (p v) := hn r _ (hp v)
  obtain ⟨B,hB⟩ := linear_of_additive_field_two f (fun x y => by
    apply LinearMap.ext
    intro w
    rw [LinearMap.add_apply,hf,hf,hf,map_add,map_add])
  exact ⟨B,fun x hx r => by rw [hB,hf,hid _ hx]; exact (hn r x hx).symm⟩

theorem remove_mixed (h : a.Law j) (hk : a.Law k)
    (he : ∀ v, a.middleSquare j v = 0)
    (hz : ∀ r, alternating hk r = 0 → ∀ x, a.c x = 0 → a.mix j r x = 0) :
    ∃ T : Vec d →ₗ[F] Vec e, ∀ x, a.c x = 0 → ∀ r, a.mix j r x = a.pair k r (T x.2) := by
  obtain ⟨B,hB⟩ := linear_mixed h he
  let D := alternating hk
  obtain ⟨J,hJ⟩ := dual_pseudoinverse D
  refine ⟨J.comp B,fun x hx r => ?_⟩
  have hb : B x.2 ∈ LinearMap.range D := by
    apply (dual_mem_range_iff D _).mpr
    intro w hw
    rw [hB _ hx]
    exact hz w (LinearMap.ext fun v => (pair_swap w v).trans (hw v)) x hx
  obtain ⟨v,hv⟩ := hb
  rw [← hB _ hx,pair_swap,LinearMap.comp_apply,← hv]
  exact (LinearMap.congr_fun (hJ v) r).symm

end Gruppen2048.Binary.Fourth.Flat.Base
