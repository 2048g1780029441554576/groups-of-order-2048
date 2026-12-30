module
public import Gruppen2048.FlatLGroup

/-! Die gepackten Tabellen stellen die bewiesenen Kernnormalformen dar. -/

@[expose] public section
namespace Gruppen2048.Flat.L

open scoped commutatorElement
open Binary Chain PC
variable {i : I} {G : Type} [Group G]

set_option maxHeartbeats 8000000
set_option Elab.async false

def code (a b e f : Fin 2) : I := ⟨a.val+2*b.val+4*e.val+8*f.val,by omega⟩
def digits (a : K i) : Box 6 :=
  (⟨a.x.val%8,by change _ < 8; omega⟩,
   ⟨a.x.val/8%4,by change _ < 4; omega⟩,
   ⟨a.x.val/32,by omega⟩)

def encode (i : I) (x : Box 6) : K i :=
  elt (x.1.val + 8*x.2.1.val + 32*x.2.2.val)

theorem enc : ∀ i, ∀ a : K i, encode i (digits a) = a := by decide +kernel
theorem dec : ∀ i x, digits (encode i x) = x := by decide +kernel

def digitsEquiv (i : I) : K i ≃ Box 6 := ⟨digits,encode i,enc i,dec i⟩

theorem digits_mul : ∀ a b e f, ∀ x : K (code a b e f), ∀ k,
    digits (x*gen k) = (Table.long a b e f).prod (digits x) (digits (gen k : K (code a b e f))) := by
  have hh : ∀ a b e f, ∀ x : K (code a b e f), ∀ k : Fin 3,
      x * gen k = encode (code a b e f) ((Table.long a b e f).prod (digits x) (digits (gen k : K (code a b e f)))) := by
    decide +kernel
  intro a b e f x k
  rw [hh]
  exact dec (code a b e f) ((Table.long a b e f).prod (digits x) (digits (gen k : K (code a b e f))))

theorem r_eq : ∀ i, (r : K i) = ⁅(w : K i),z⁆ := by decide +kernel

theorem detect {f g : K i →* G} (hw : f w = g w) (hz : f z = g z) : f = g := by
  have hr : f r = g r := by rw [r_eq,map_commutatorElement,map_commutatorElement,hw,hz]
  have hg (k) : f (gen k) = g (gen k) := by
    unfold gen
    split
    · exact hw
    split
    · exact hr
    exact hz
  ext a
  induction a using ind with
  | h => rw [map_one,map_one]
  | step a h k => rw [map_mul,map_mul,h,hg]

structure Coord (p : Frame G 6) (i : I) where
  e : K i ≃* p.core
  ew : (e w).val = p.w
  ez : (e z).val = p.z

theorem coord [Finite G] (p : Frame G 6) (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) :
    ∃ i, Nonempty (Coord p i) := by
  obtain ⟨a,b,e,f,h⟩ := p.table4
  let E := (digitsEquiv (code a b e f)).trans (p.normalForm he)
  have hg (x : K (code a b e f)) (k : Fin 3) : E (x * gen k) = E x * E (gen k) := by
    apply Subtype.ext
    change (p.word (digits (x*gen k))).val = _
    rw [digits_mul]
    exact h.read_prod _ _
  have hm (x y) : E (x*y) = E x * E y := by
    induction y using ind with
    | h =>
      have ho : E 1 = 1 := by
        apply Subtype.ext
        change (p.word (digits (1 : K (code a b e f)))).val = 1
        simp [Frame.word,digits,show (1 : K (code a b e f)).x = 0 from rfl]
      rw [mul_one,ho,mul_one]
    | step y ih k => rw [← mul_assoc,hg,hg,ih,mul_assoc]
  refine ⟨code a b e f,⟨⟨⟨E,hm⟩,?_,?_⟩⟩⟩
  · change (p.word (digits (w : K (code a b e f)))).val = _
    simp [Frame.word,digits,w,elt]
  · change (p.word (digits (z : K (code a b e f)))).val = _
    simp [Frame.word,digits,z,elt]

namespace Coord
variable {p : Frame G 6} (c : Coord p i)

def map : K i →* G := p.core.subtype.comp c.e.toMonoidHom

theorem inj : Function.Injective c.map := Subtype.val_injective.comp c.e.injective

@[simp] theorem map_w : c.map w = p.w := c.ew
@[simp] theorem map_z : c.map z = p.z := c.ez
@[simp] theorem map_r : c.map r = p.r := by rw [r_eq,map_commutatorElement,map_w,map_z]; rfl

end Coord
end Gruppen2048.Flat.L
