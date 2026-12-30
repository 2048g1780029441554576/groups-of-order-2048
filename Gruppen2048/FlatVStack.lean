module
public import Gruppen2048.FlatVDouble

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

variable {N G : Type} [Group N] [Group G]
namespace Step
variable {r s t : Step N} {d e f : N}

structure Over (r s : Step N) (d : N) : Prop where
  cross : ∀ a, s.α (r.α a) * d = d * r.α (s.α a)
  lower : d * r.α d * r.q = s.α r.q
  upper : s.α d * d * r.α s.q = s.q

theorem by_inc {r : Step N} (a b : N) :
    r.inc a * r.top * r.inc b = r.inc (a * r.α b) * r.top := by
  rw [mul_assoc,r.push,← mul_assoc,← map_mul]

theorem by_top {r : Step N} (a b : N) :
    r.inc a * r.top * (r.inc b * r.top) = r.inc (a * r.α b * r.q) := by
  rw [← mul_assoc,by_inc,mul_assoc,r.square,← map_mul]

def stackAction (h : Over r s d) : r.M →* r.M :=
  r.extend (r.inc.comp s.α) (r.inc d * r.top)
    (by rw [by_top,h.lower];rfl)
    (fun x => by
      change r.inc d * r.top * r.inc (s.α x) = r.inc (s.α (r.α x)) * (r.inc d * r.top)
      rw [by_inc,← mul_assoc,← map_mul,h.cross])

@[simp] theorem stack_inc (h : Over r s d) (x : N) :
    stackAction h (r.inc x) = r.inc (s.α x) := by rw [stackAction,extend_inc];rfl

@[simp] theorem stack_top (h : Over r s d) :
    stackAction h r.top = r.inc d * r.top := by rw [stackAction,extend_top]

theorem expand {H : Type} [Group H] {u v : N →* H} {a : H}
    (h : ∀ x, u x * a = a * v x) :
    u = (MulAut.conj a).toMonoidHom.comp v := by
  ext x
  exact eq_mul_inv_iff_mul_eq.mpr (h x)

theorem shrink {H : Type} [Group H] {u v : N →* H} {a : H}
    (h : u = (MulAut.conj a).toMonoidHom.comp v) (x : N) : u x * a = a * v x :=
  eq_mul_inv_iff_mul_eq.mp (DFunLike.congr_fun h x)

theorem by_parts {r : Step N} {H : Type} [Group H] (u v : r.M →* H) (a : H)
    (h : ∀ x, u (r.inc x) * a = a * v (r.inc x))
    (ht : u r.top * a = a * v r.top) (x : r.M) : u x * a = a * v x :=
  shrink (r.detect (fun x => eq_mul_inv_iff_mul_eq.mpr (h x)) (eq_mul_inv_iff_mul_eq.mpr ht)) x

def stack (h : Over r s d) : Step r.M where
  α := stackAction h
  q := r.inc s.q
  fix := by rw [stack_inc,s.fix]
  cross := by
    apply by_parts ((stackAction h).comp (stackAction h)) (MonoidHom.id _) _
    · intro x
      simp only [MonoidHom.comp_apply,MonoidHom.id_apply,stack_inc,← map_mul,s.cross]
    simp only [MonoidHom.comp_apply,MonoidHom.id_apply,stack_top,map_mul,stack_inc]
    rw [← mul_assoc,← map_mul,by_inc,h.upper]

def Diamond (r s t : Step N) (d e f : N) :=
  f * s.α e * d = t.α d * e * r.α f

theorem parallel (h : Over r s d) (k : Over r t e) (l : Over s t f)
    (hd : Diamond r s t d e f) : Over (stack h) (stack k) (r.inc f) := by
  constructor
  · apply by_parts ((stackAction k).comp (stackAction h)) ((stackAction h).comp (stackAction k)) _
    · intro x
      simp only [MonoidHom.comp_apply,stack_inc,← map_mul,l.cross]
    simp only [MonoidHom.comp_apply,stack_top,map_mul,stack_inc]
    rw [← mul_assoc,← map_mul,by_inc,← mul_assoc,← map_mul,← mul_assoc,← map_mul,hd]
  · change r.inc f * stackAction h (r.inc f) * r.inc s.q = stackAction k (r.inc s.q)
    rw [stack_inc,stack_inc,← map_mul,← map_mul,l.lower]
  change stackAction k (r.inc f) * r.inc f * stackAction h (r.inc t.q) = r.inc t.q
  rw [stack_inc,stack_inc,← map_mul,← map_mul,l.upper]

end Step

end Gruppen2048.Flat.V
