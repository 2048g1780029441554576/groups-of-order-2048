module

public import Gruppen2048.LayerPresentation

/-! Die Differenz zweier transportierter Faktoren bildet wieder einen
verdrehten Kozyklus. Zum Spalten genügt ein Test auf Erzeugerpaaren. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Presentation

open Third Third.Pairing

variable {d e : ℕ} {s : Family d e} {M : Type} [AddCommGroup M]

structure Law (s : Family d e) (M : Type) [AddCommGroup M] where
  act : Vec d → M →+ M
  add : ∀ x y u, act (x+y) u = act x u + act y u
  zero : ∀ u, act 0 u = 0
  nil : ∀ x y v, act x (act y v) = 0
  c : Twist s → Twist s → M
  norm : Normal c
  assoc : ∀ u v z, diff c u v z = act u.2 (c v z)

namespace Law

variable (b : Law s M)

structure Ext (b : Law s M) where
  val : M
  base : Twist s

@[ext] theorem ext {x y : b.Ext} (h : x.val = y.val) (p : x.base = y.base) : x = y := by
  cases x; cases y; congr

instance : Monoid b.Ext where
  one := ⟨0,1⟩
  mul x y := ⟨x.val + y.val + b.act x.base.2 y.val + b.c x.base y.base, x.base*y.base⟩
  one_mul x := ext b (by
    change 0 + x.val + b.act 0 x.val + b.c 1 x.base = x.val
    rw [zero_add,b.zero,b.norm.left,add_zero,add_zero]) (one_mul _)
  mul_one x := ext b (by
    change x.val + 0 + b.act x.base.2 0 + b.c x.base 1 = x.val
    rw [map_zero,b.norm.right,add_zero,add_zero,add_zero]) (mul_one _)
  mul_assoc x y z := by
    refine ext b ?_ (mul_assoc _ _ _)
    change x.val + y.val + b.act x.base.2 y.val + b.c x.base y.base + z.val +
      b.act (x.base.2+y.base.2) z.val + b.c (x.base*y.base) z.base =
      x.val + (y.val+z.val+b.act y.base.2 z.val+b.c y.base z.base) +
      b.act x.base.2 (y.val+z.val+b.act y.base.2 z.val+b.c y.base z.base) +
      b.c x.base (y.base*z.base)
    rw [b.add,map_add,map_add,map_add,b.nil,← b.assoc,diff]
    abel

def down : b.Ext →* Twist s where
  toFun x := x.base
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev W (s : Family d e) := firstFactor s
abbrev X (s : Family d e) := genH s

structure Tests (l : Vec e → M) : Prop where
  zero : l 0 = 0
  add : ∀ a c, l (a+c) = l a + l c + b.c (W s a) (W s c)
  mixed : ∀ i w, b.act (unit i) (l w) + b.c (X s i) (W s w) = b.c (W s w) (X s i)
  square : ∀ i, b.c (X s i) (X s i) = l (cross s (unit i) (unit i))
  swap : ∀ i j, i ≠ j →
    let w := cross s (unit i) (unit j) + cross s (unit j) (unit i)
    b.c (X s i) (X s j) =
      l w + b.c (X s j) (X s i) + b.c (W s w) (X s j * X s i)

variable {b} {l : Vec e → M} (h : b.Tests l)

def lifts (h : b.Tests l) : Lifts b.down where
  w a := ⟨l a,W s a⟩
  x i := ⟨0,X s i⟩
  downW _ := rfl
  downX _ := rfl
  add a c := by
    refine ext b ?_ ((middle s).add a c)
    change l (a+c) = l a + l c + b.act 0 (l c) + b.c (W s a) (W s c)
    rw [b.zero,add_zero,h.add]
  zero := ext b h.zero rfl
  comm i a := by
    refine ext b ?_ ((middle s).comm a (X s i)).symm
    change 0 + l a + b.act (unit i) (l a) + b.c (X s i) (W s a) =
      l a + 0 + b.act 0 0 + b.c (W s a) (X s i)
    rw [zero_add,add_zero,map_zero,add_zero,add_assoc,h.mixed]
  sq i := by
    refine ⟨cross s (unit i) (unit i),ext b ?_ (Prod.ext ?_ (twice _))⟩
    · change 0 + 0 + b.act (unit i) 0 + b.c (X s i) (X s i) = _
      rw [map_zero,add_zero,add_zero,zero_add,h.square]
    · change (0 : Vec e) + 0 + cross s (unit i) (unit i) = _
      rw [add_zero,zero_add]; rfl
  swap i j := by
    by_cases he : i = j
    · subst j
      refine ⟨0,?_⟩
      rw [show (⟨l 0,W s 0⟩ : b.Ext) = 1 from ext b h.zero rfl,one_mul]
    let w := cross s (unit i) (unit j) + cross s (unit j) (unit i)
    refine ⟨w,ext b ?_ (Prod.ext ?_ ?_)⟩
    · change 0 + 0 + b.act (unit i) 0 + b.c (X s i) (X s j) =
        l w + (0 + 0 + b.act (unit j) 0 + b.c (X s j) (X s i)) + b.act 0 _ +
          b.c (W s w) (X s j * X s i)
      simp only [map_zero,b.zero,add_zero,zero_add]
      exact h.swap i j he
    · change (0 : Vec e) + 0 + cross s (unit i) (unit j) =
        w + (0 + 0 + cross s (unit j) (unit i)) + cross s 0 (unit j + unit i)
      have hh : cross s 0 (unit j + unit i) = 0 := by simp [cross]
      simp only [hh,add_zero,zero_add]
      unfold w
      rw [add_assoc,twice,add_zero]
    · change unit i + unit j = 0 + (unit j + unit i)
      rw [zero_add,add_comm]

include h in
theorem split :
    ∃ f : Twist s → M, (∀ a, f (W s a) = l a) ∧
      ∀ x y, f (x*y) = f x + f y + b.act x.2 (f y) + b.c x y := by
  obtain ⟨g,hg,hw⟩ := (lifts h).section_exists
  refine ⟨fun x => (g x).val,fun a => congrArg Ext.val (hw a),fun x y => ?_⟩
  dsimp only
  rw [map_mul]
  change (g x).val + (g y).val + b.act (b.down (g x)).2 (g y).val +
    b.c (b.down (g x)) (b.down (g y)) = _
  rw [hg,hg]

#print axioms split

end Law
end Gruppen2048.Binary.Fourth.Layer.Presentation
