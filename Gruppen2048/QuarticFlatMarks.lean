module

public import Gruppen2048.QuarticFlatPolar

/-! Linear marks on the radical and their compatibility with squares in the character kernel. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F}

theorem extend_character (a : Base d e) (f : Vec d → F)
    (h : ∀ x y, a.C x = 0 → a.C y = 0 → f (x+y) = f x + f y) :
    ∃ n : Covec d, ∀ x, a.C x = 0 → n x = f x := by
  obtain ⟨w,_,hw⟩ := a.cosets
  let v : Vec d := (w 1).2
  have hv : a.C v = 1 := hw 1
  let p := fun x => x + a.C x • v
  have hp (x) : a.C (p x) = 0 := by
    dsimp only [p]; rw [map_add,map_smul,hv,smul_eq_mul,mul_one,tensor_add_self]
  have he (x y) : p (x+y) = p x + p y := by
    dsimp only [p]; rw [map_add,add_smul]; abel
  exact ⟨lineAdditive (fun x => f (p x)) (fun x y => by rw [he,h _ _ (hp _) (hp _)]),
    fun x hx => by simp [lineAdditive_apply,p,hx]⟩

theorem mark (h : a.Law j) {r : Vec e} (hr : ∀ w, a.pair j r w = 0) :
    ∃ n : Covec d, ∀ x : a.Q, a.c x = 0 →
      skewBit j (firstFactor a.S r) x = n x.2 := by
  let R := firstFactor a.S r
  let lift : Vec d → a.Q := fun v => (0,v)
  let f := fun v => skewBit j R (lift v)
  have he (x : a.Q) (hx : a.c x = 0) : skewBit j R x = f x.2 := by
    have hh : firstFactor a.S x.1 * lift x.2 = x := by
      change (x.1+0+cross a.S 0 x.2,0+x.2) = x
      simp [cross]; rfl
    have hm := skew_mul (y := firstFactor a.S x.1) (z := lift x.2) h (a.first r)
      (a.kills (a.first _)) hx
    rw [hh,show skewBit j _ (firstFactor a.S x.1) = 0 from hr x.1,zero_add] at hm
    exact hm
  obtain ⟨n,hn⟩ := a.extend_character f fun v w hv hw => by
    have hh := he (lift v * lift w) (by rw [a.mul,show a.c (lift v) = 0 from hv,
      show a.c (lift w) = 0 from hw,zero_add])
    exact hh.symm.trans (skew_mul (y := lift v) (z := lift w) h (a.first r) hv hw)
  exact ⟨n,fun x hx => (he x hx).trans (hn x.2 hx).symm⟩

theorem tap_add (a : Base d e) (u v : Vec e) :
    firstFactor a.S (u+v) = firstFactor a.S u * firstFactor a.S v := by
  change (u+v,(0 : Vec d)) = (u+v+cross a.S 0 0,0+0)
  simp [cross]

theorem tap_mul (a : Base d e) (u : Vec e) (x : a.Q) :
    firstFactor a.S u * x = (u + x.1,x.2) := by
  change (u+x.1+cross a.S 0 x.2,0+x.2) = _
  simp [cross]

theorem exchange (a : Base d e) (x y : a.Q) :
    x*y = firstFactor a.S (cross a.S x.2 y.2 + cross a.S y.2 x.2) * (y*x) := by
  rw [tap_mul]
  change (x.1+y.1+cross a.S x.2 y.2,x.2+y.2) =
    (_ + (y.1+x.1+cross a.S y.2 x.2),y.2+x.2)
  apply Prod.ext
  · dsimp only
    rw [add_add_add_comm _ _ (y.1+x.1),twice,add_zero]
    abel
  · exact add_comm _ _

theorem obstruction (h : a.Law j) {v w : Vec d} (hv : a.C v = 0) (hw : a.C w = 0) :
    skewBit j (firstFactor a.S (quad a.S v)) ((0,w) : a.Q) =
      let u := firstFactor a.S (cross a.S v w + cross a.S w v)
      skewBit j u ((0,v) : a.Q) + j u u := by
  let x : a.Q := (0,v)
  let y : a.Q := (0,w)
  have hh := skew_bracket h (x := x) (y := y) hv hw (a.first _) (a.exchange x y)
  rw [← sq,twist_square] at hh
  exact hh

end Gruppen2048.Binary.Fourth.Flat.Base
