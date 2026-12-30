module
public import Gruppen2048.FlatWTrans

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
open L
variable {i : Index} {p t : Triple i.N}

theorem vary_inj (v : i.N) {a b c d : Form} (j : ℕ)
    (h : vary v a b j = vary v c d j) :
    a.val.testBit j = c.val.testBit j ∧ b.val.testBit j = d.val.testBit j := by
  have he := mul_left_cancel h
  refine ⟨congrArg Step.M.flag he,?_⟩
  have hh : ∀ l, ∀ e f : Bool, (if e then (L.v : K l) else 1) =
      (if f then (L.v : K l) else 1) → e = f := by decide +kernel
  exact hh i.old _ _ (congrArg Step.M.low he)

theorem data_inj (s : Site) {a b c d : Form} (h : s.data a b = s.data c d) :
    a = c ∧ b = d := by
  have r := vary_inj s.base.r 0 (a:=a) (b:=b) (c:=c) (d:=d) (congrArg Six.r h)
  have l := vary_inj s.base.s 2 (a:=a) (b:=b) (c:=c) (d:=d) (congrArg Six.s h)
  have t := vary_inj s.base.t 5 (a:=a) (b:=b) (c:=c) (d:=d) (congrArg Six.t h)
  have j := vary_inj s.base.d 1 (a:=a) (b:=b) (c:=c) (d:=d) (congrArg Six.d h)
  have k := vary_inj s.base.e 3 (a:=a) (b:=b) (c:=c) (d:=d) (congrArg Six.e h)
  have m := vary_inj s.base.f 4 (a:=a) (b:=b) (c:=c) (d:=d) (congrArg Six.f h)
  have u : Function.Injective unpack6 := Function.LeftInverse.injective six_right
  constructor
  · exact u (by simp only [unpack6,r.1,l.1,t.1,j.1,k.1,m.1])
  exact u (by simp only [unpack6,r.2,l.2,t.2,j.2,k.2,m.2])

def Off {G : Type} [Group G] (w x y : G) := x = y ∨ x = w*y

theorem Off.sq {x y : t.M} (h : Off (t.inc i.W) x y) (ht : Valid t) : x*x = y*y := by
  rcases h with rfl|rfl
  · rfl
  have hh : t.inc i.W * t.inc i.W = 1 := ht.tip.sq
  rw [mul_assoc,← mul_assoc y,← ht.tip_central y, mul_assoc (t.inc i.W) y,
    ← mul_assoc,hh,one_mul]

theorem Off.cm {x y u v : t.M} (h : Off (t.inc i.W) x y)
    (g : Off (t.inc i.W) u v) (ht : Valid t) : ⁅x,u⁆ = ⁅y,v⁆ := by
  have aux {a b z : t.M} (hc : Off (t.inc i.W) a b) : ⁅a,z⁆ = ⁅b,z⁆ := by
    rcases hc with rfl|rfl
    · rfl
    rw [commutatorElement_def,commutatorElement_def,mul_inv_rev,← mul_assoc,
        mul_assoc (t.inc i.W) b, mul_assoc (t.inc i.W),
        ht.tip_central (b*z*b⁻¹),mul_assoc _ (t.inc i.W),mul_inv_cancel,mul_one]
  rw [aux h,← commutatorElement_inv,aux g,commutatorElement_inv]

theorem Standard.actual_eq {e : p.M ≃* t.M} (h : Standard e) (ht : Valid t)
    (hx : Off (t.inc i.W) (e p.X) t.X) (hy : Off (t.inc i.W) (e p.Y) t.Y)
    (hz : Off (t.inc i.W) (e p.Z) t.Z) : actual p = actual t := by
  have sq {x : p.M} {y : t.M} {r s : Step i.N}
      (a : Stamp p.inc x r) (b : Stamp t.inc y s) (c : Off (t.inc i.W) (e x) y) : r.q = s.q := by
    apply t.inj
    rw [← h,← a.sq,map_mul,c.sq ht,b.sq]
  have aa : p.d = t.d := t.inj (by rw [← h,p.own.a,map_commutatorElement,hy.cm hx ht,← t.own.a])
  have bb : p.e = t.e := t.inj (by rw [← h,p.own.b,map_commutatorElement,hz.cm hx ht,← t.own.b])
  have cc : p.f = t.f := t.inj (by rw [← h,p.own.c,map_commutatorElement,hz.cm hy ht,← t.own.c])
  rw [actual,actual,sq p.own.one t.own.one hx,sq p.own.two t.own.two hy,
    sq p.own.three t.own.three hz,aa,bb,cc]

end Steps
end Gruppen2048.Flat.V
