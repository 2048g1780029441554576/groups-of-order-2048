module
public import Gruppen2048.FlatSGroup

/-! Die gepackten Tabellen stellen die bewiesenen Kernnormalformen dar. -/

@[expose] public section
namespace Gruppen2048.Flat.S

open scoped commutatorElement
open Binary Chain PC
variable {i : I} {G : Type} [Group G]

set_option maxHeartbeats 8000000
set_option Elab.async false

def code (a b : Fin 2) : I := ⟨a.val+2*b.val,by omega⟩
def digits (a : K i) : Box 5 :=
  (⟨a.x.val%4,by change _ < 4; omega⟩,
   ⟨a.x.val/4%4,by change _ < 4; omega⟩,
   ⟨a.x.val/16,by omega⟩)

def encode (i : I) (x : Box 5) : K i :=
  elt (x.1.val + 4*x.2.1.val + 16*x.2.2.val)

theorem enc : ∀ i, ∀ a : K i, encode i (digits a) = a := by decide +kernel
theorem dec : ∀ i x, digits (encode i x) = x := by decide +kernel

def digitsEquiv (i : I) : K i ≃ Box 5 := ⟨digits,encode i,enc i,dec i⟩

theorem digits_mul : ∀ a b, ∀ x : K (code a b), ∀ k,
    digits (x*gen k) = (Table.short a b).prod (digits x) (digits (gen k : K (code a b))) := by
  have hh : ∀ a b, ∀ x : K (code a b), ∀ k : Fin 3,
      x * gen k = encode (code a b) ((Table.short a b).prod (digits x) (digits (gen k : K (code a b)))) := by
    decide +kernel
  intro a b x k
  rw [hh]
  exact dec (code a b) ((Table.short a b).prod (digits x) (digits (gen k : K (code a b))))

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

structure Coord (p : Frame G 5) (i : I) where
  e : K i ≃* p.core
  ew : (e w).val = p.w
  ez : (e z).val = p.z

theorem coord [Finite G] (p : Frame G 5) (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) :
    ∃ i, Nonempty (Coord p i) := by
  obtain ⟨a,b,h⟩ := p.table3
  let e := (digitsEquiv (code a b)).trans (p.normalForm he)
  have hg (x : K (code a b)) (k : Fin 3) : e (x * gen k) = e x * e (gen k) := by
    apply Subtype.ext
    change (p.word (digits (x*gen k))).val = _
    rw [digits_mul]
    exact h.read_prod _ _
  have hm (x y) : e (x*y) = e x * e y := by
    induction y using ind with
    | h =>
      have ho : e 1 = 1 := by
        apply Subtype.ext
        change (p.word (digits (1 : K (code a b)))).val = 1
        simp [Frame.word,digits,show (1 : K (code a b)).x = 0 from rfl]
      rw [mul_one,ho,mul_one]
    | step y ih k => rw [← mul_assoc,hg,hg,ih,mul_assoc]
  refine ⟨code a b,⟨⟨⟨e,hm⟩,?_,?_⟩⟩⟩
  · change (p.word (digits (w : K (code a b)))).val = _
    simp [Frame.word,digits,w,elt]
  · change (p.word (digits (z : K (code a b)))).val = _
    simp [Frame.word,digits,z,elt]

namespace Coord
variable {p : Frame G 5} (c : Coord p i)

def map : K i →* G := p.core.subtype.comp c.e.toMonoidHom

theorem inj : Function.Injective c.map := Subtype.val_injective.comp c.e.injective

@[simp] theorem map_w : c.map w = p.w := c.ew
@[simp] theorem map_z : c.map z = p.z := c.ez
@[simp] theorem map_r : c.map r = p.r := by rw [r_eq,map_commutatorElement,map_w,map_z]; rfl

end Coord
end Gruppen2048.Flat.S
