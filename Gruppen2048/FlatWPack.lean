module
public import Gruppen2048.FlatWArithmetic

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Fast
variable {G : Type} [Group G] {k : ℕ} {m : M}

structure Pack (G : Type) [Group G] (k : ℕ) (m : M) where
  code : G → ℕ
  unit : code 1 = 0
  mul : ∀ a b, m (code a) (code b) = code (a*b)
  bound : ∀ a, code a < k
  inj : Function.Injective code

namespace Pack
variable (c : Pack G k m)

theorem times_code (a b : G) : times m (c.code a) (c.code b) = c.code (a*b) := by
  unfold times
  split
  next h => rw [c.inj (h.trans c.unit.symm),one_mul]
  split
  next h => rw [c.inj (h.trans c.unit.symm),mul_one]
  exact c.mul a b

theorem pow_code (a : G) (n : ℕ) : pow m (c.code a) n = c.code (a^n) := by
  induction n with
  | zero => rw [pow,pow_zero,c.unit]
  | succ n ih => rw [pow,ih,c.times_code,pow_succ]

theorem low (x : G) (b : Bool) : join k (c.code x) b % k = c.code x := by
  cases b <;> simp [join,Nat.mod_eq_of_lt (c.bound x)]

theorem high (x : G) (b : Bool) : bitAt k (join k (c.code x) b) = b := by
  have hx := c.bound x
  cases b <;> simp [bitAt,join,not_le.mpr hx]

def lift (s : Step G) (f : ℕ → ℕ) (q : ℕ)
    (hf : ∀ a, f (c.code a) = c.code (s.α a)) (hq : q = c.code s.q) :
    Pack s.M (2*k) (up k m f q) where
  code a := join k (c.code a.low) a.flag
  unit := by change c.code 1 + 0 = 0;rw [c.unit]
  mul a b := by
    change up k m f q (join k (c.code a.low) a.flag) (join k (c.code b.low) b.flag) =
      join k (c.code (a.low*s.turn a.flag b.low*s.carry a.flag b.flag)) (a.flag ^^ b.flag)
    simp only [up,c.high,c.low,Step.turn,Step.carry,hf,hq]
    cases a.flag <;> cases b.flag <;> simp [c.times_code]
  bound a := by
    have := c.bound a.low
    unfold join;split <;> omega
  inj := by
    rintro ⟨x,a⟩ ⟨y,b⟩ he
    have hl := congrArg (· % k) he
    have hh := congrArg (bitAt k) he
    simp only [c.low] at hl
    simp only [c.high] at hh
    rw [c.inj hl,hh]

theorem over_code {r s : Step G} {d : G} (h : Step.Over r s d)
    {f : ℕ → ℕ} (hf : ∀ a, f (c.code a) = c.code (s.α a)) (a : r.M) :
    over k m f (c.code d) (join k (c.code a.low) a.flag) =
      join k (c.code ((Step.stack h).α a).low) ((Step.stack h).α a).flag := by
  obtain ⟨x,b⟩ := a
  change over k m f (c.code d) (join k (c.code x) b) =
    join k (c.code (r.inc (s.α x)*(if b then r.inc d*r.top else 1)).low)
      (r.inc (s.α x)*(if b then r.inc d*r.top else 1)).flag
  rw [over,c.low,c.high,hf]
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,mul_one];rfl
  simp only [↓reduceIte,← mul_assoc,← map_mul,c.times_code]
  rw [show r.inc (s.α x*d)*r.top = Step.M.mk (s.α x*d) true from r.form _ true]
  rfl
end Pack
end Fast
end Gruppen2048.Flat.V
