module
public import Gruppen2048.FlatObstruction
@[expose] public section
namespace Gruppen2048.Flat.Table.Laws
open scoped commutatorElement
variable {G : Type} [Group G] {w r z : G} {t : Table} (h : t.Laws w r z)
include h

theorem read_power (a : t.Code) (i : ℕ) :
    t.read w r z (t.power a i) = (t.read w r z a)^i := by
  induction i with
  | zero => rw [power,h.read_pack]; simp [eval]
  | succ i ih => rw [power,h.read_prod,ih,pow_succ]

theorem reject (hr : r = ⁅w,z⁆) (hi : Function.Injective (t.read w r z))
    (W R Z u v : t.Code) (hu : t.read w r z u = w) (hv : t.read w r z v = z)
    (test : t.fails W R Z u v = true) (g : G) (a : t.Code)
    (ha : t.read w r z a = g^2)
    (hW : g*w*g⁻¹ = t.read w r z W) (hZ : g*z*g⁻¹ = t.read w r z Z) : False := by
  rw [fails,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at test
  let f := MulAut.conj g
  have hw : f w = t.read w r z W := hW
  have hz : f z = t.read w r z Z := hZ
  have hh := congrArg (t.read w r z) test.1
  simp only [h.read_prod,← hw,← hz] at hh
  have hR : f r = t.read w r z R := by
    apply mul_right_cancel (b := f z * f w)
    rw [hh,hr,map_commutatorElement,commutatorElement_def]
    group
  have act (x : t.Code) : t.read w r z (t.apply3 W R Z x) = f (t.read w r z x) := by
    rw [apply3,h.read_prod,h.read_prod,h.read_power,h.read_power,h.read_power,
      ← hw,← hR,← hz,← map_pow,← map_pow,← map_pow,← map_mul,← map_mul]
    rfl
  apply test.2 a.1 a.2.1 a.2.2
  · apply hi
    change t.read w r z (t.apply3 W R Z a) = t.read w r z a
    rw [act,ha]; unfold f; rw [MulAut.conj_apply]
    group
  · apply hi
    change t.read w r z (t.prod (t.apply3 W R Z Z) a) = t.read w r z (t.prod a v)
    rw [h.read_prod,h.read_prod,hv,act,← hz,ha]
    simp only [f,MulAut.conj_apply,sq,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  · apply hi
    change t.read w r z (t.prod (t.apply3 W R Z W) a) = t.read w r z (t.prod a u)
    rw [h.read_prod,h.read_prod,hu,act,← hw,ha]
    simp only [f,MulAut.conj_apply,sq,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]

end Gruppen2048.Flat.Table.Laws
