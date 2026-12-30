module

public import Gruppen2048.QuarticFlatManySection

/-! A normalized lift on the kernel of the distinguished character. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F}
    {s : Covec e} {n : Vec d →ₗ[F] Covec e}

structure Lift (a : Base d e) (s : Covec e) (n : Vec d →ₗ[F] Covec e) where
  q : Section s
  t : Vec d → Vec d → M s
  left : ∀ x, t 0 x = 0
  right : ∀ x, t x 0 = 0
  proj : ∀ x y, a.C x = 0 → a.C y = 0 → (L s).proj (t x y) = cross a.S x y
  assoc : ∀ x y z, a.C x = 0 → a.C y = 0 → a.C z = 0 →
    t x y + t (x+y) z = t y z + t x (y+z) + (L s).inc (fromField (n x (cross a.S y z)))
  square : ∀ x, a.C x = 0 → n x = s → q.read (t x x) = 0
  skew : ∀ x y, a.C x = 0 → a.C y = 0 → n x = 0 → n y = 0 → q.read (t x y) = q.read (t y x)

theorem lift_exists (h : Fits a s n) : Nonempty (Lift a s n) := by
  obtain ⟨p,hp,hi⟩ := a.proj_exists
  obtain ⟨q⟩ := section_exists s
  let B := (Action n).comp p
  obtain ⟨t,ht,hu⟩ := restricted_lift (a := a) (L s) (Action n) p
    (fun x y => (fits_iff a s n).mp h _ _ (hp x) (hp y))
  obtain ⟨b,hb⟩ := Layers.normalizing_param ht q.splits
  let u := (L s).shifted t b
  have hl : (L s).Law B u := Layers.shifted_law ht b
  have he (x y) (hx : a.C x = 0) (hy : a.C y = 0) : (L s).proj (u x y) = cross a.S x y := by
    unfold u
    rw [Layers.shifted_proj,hu,hi x hx,hi y hy]
  have hz (x) (hx : a.C x = 0) (hn : n x = 0) : B x = 0 := by
    change fromField.comp (n (p x)) = _
    rw [hi x hx,hn,LinearMap.comp_zero]
  refine ⟨⟨q,u,hl.left,hl.right,he,?_,?_,?_⟩⟩
  · intro x y z hx hy hz
    have hh := hl.cocycle x y z
    rw [he y z hy hz] at hh
    change _ = (L s).inc (fromField (n (p x) (cross a.S y z))) at hh
    rw [hi x hx] at hh
    rw [← hh]
    abel
  · intro x hx hn
    have hh := hb.1 x (by
      change fromField.comp (n (p x)) = scalar s
      rw [hi x hx,hn])
    exact (congrArg toField hh).trans (map_zero _)
  intro x y hx hy hx' hy'
  have ha := hz x hx hx'
  have hd := hz y hy hy'
  let w := Layers.skew u x y
  have hw : w+w=0 := Layers.skew_two hl x y ha hd
  have hk : q.read w = 0 := (congrArg toField (hb.2 x y ha hd)).trans (map_zero _)
  have hs : s ((L s).proj w) = 0 :=
    (congrArg toField ((carrier_double_eq_zero_iff w).mp hw)).trans (map_zero _)
  have hxy : u x y = w + u y x := (sub_add_cancel _ _).symm
  rw [hxy,q.add,hk,hs,zero_mul,zero_add,add_zero]

end Gruppen2048.Binary.Fourth.Flat.Base.Many
