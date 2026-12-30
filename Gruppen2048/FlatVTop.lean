module
public import Gruppen2048.FlatVSix

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index}

def last (x : i.N) (w : Bool) := if w then x*i.W else x

theorem last_inj (x y : i.N) (w : Bool) : last x w = last y w ↔ x = y := by
  cases w <;> simp [last]

theorem last_mul (x y : i.N) (w v : Bool) : last x w * last y v = last (x*y) (w ^^ v) := by
  have hh : i.W*i.W = 1 := by rw [Index.W,← map_mul,(v_prop _).2,map_one]
  cases w <;> cases v <;> simp only [last,Bool.false_eq_true,↓reduceIte,Bool.xor_false,Bool.xor_true,
    Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true]
  · exact (mul_assoc _ _ _).symm
  · rw [mul_assoc,centralW,← mul_assoc]
  rw [← mul_assoc,mul_assoc x i.W y,centralW y,← mul_assoc,mul_assoc,hh,mul_one]

theorem last_act (x : Addr i) (k : i.N) (w : Bool) : act x (last k w) = last (act x k) w := by
  have hw : act x i.W = i.W := by
    have hu : ∀ l, ∀ b, (rawB l b)^4 = v := by decide +kernel
    have hb : act x i.b = i.step.inc (rawB i.old ((book i).tagAt x).2.1) :=
      congrArg Images.B (act_view x)
    rw [Index.W,← last_bit,map_pow,map_pow]
    change act x i.b ^ 4 = _
    rw [hb,← map_pow,hu,← map_pow,last_bit]
  cases w <;> simp [last,hw]

theorem last_bits (k : i.N) (w : Bool) :
    Index.mark (last k w) = Index.mark k ∧ (last k w).flag = k.flag := by
  cases w
  · exact ⟨rfl,rfl⟩
  have hm : Index.mark i.W = false := Index.markv i.old
  change Index.mark (k*i.W) = _ ∧ (k*i.W).flag = _
  rw [Index.mark_mul,hm,Index.flag_mul,show i.W.flag = false from rfl,Bool.xor_false,Bool.xor_false]
  exact ⟨rfl,rfl⟩

theorem vary_last (k : i.N) (a b : Form) (j : ℕ) :
    vary k a b j = last (vary k a 0 j) (b.val.testBit j) := by
  have hz : (0 : Form).val.testBit j = false := by simp
  rw [vary,vary,hz]
  cases b.val.testBit j
  · rfl
  change _ = _ * _ * i.W
  rw [mul_assoc,← centralW (extra i (a.val.testBit j) false)]
  congr 1
  change Step.M.mk v (a.val.testBit j) = Step.M.mk (v*1*1) (false ^^ a.val.testBit j)
  rw [mul_one,mul_one,Bool.false_xor]

theorem last_meets (x y : Addr i) (a b d : i.N) (p q r : Bool) :
    Meets x y (last a p) (last b q) (last d r) ↔ Meets x y a b d := by
  simp only [meets_iff,last_act,last_mul,Bool.xor_self,Bool.false_xor,last_inj]

theorem last_diamond (x y z : Addr i) (d e f : i.N) (l m n : Bool) :
    last f n * act y (last e m) * last d l = act z (last d l) * last e m * act x (last f n) ↔
      f * act y e * d = act z d * e * act x f := by
  have hh : ((n ^^ m) ^^ l) = ((l ^^ m) ^^ n) := by cases l <;> cases m <;> cases n <;> rfl
  simp only [last_act,last_mul,hh,last_inj]
end Gruppen2048.Flat.V
