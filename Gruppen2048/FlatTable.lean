module

public import Gruppen2048.FlatRelations

/-! Berechenbare Multiplikation der Normalformen aus den Parametern
der kurzen Präsentationen. -/

@[expose] public section

namespace Gruppen2048.Flat

structure Table where
  m : ℕ
  pos : 0 < m
  κ : ℕ
  γ : ℕ
  η : ℕ
  last : ℕ × ℕ

namespace Table

abbrev Low := ℕ × ℕ

variable (t : Table)

abbrev Code := Fin t.m × Fin 4 × Fin 4

def low (x y : Low) : Low :=
  ((x.1 + (y.1 + 4*t.κ*x.2*y.1)) % t.m,(x.2+y.2) % 4)

def times (x : Low) : ℕ → Low
  | 0 => (0,0)
  | j+1 => t.low (times x j) x

def rw₀ : Low := t.low (0,3) (1,0)

def rr₀ : Low := t.low (t.low (t.low (0,3) (2,0)) (0,2*t.γ)) (4*t.η,0)

def rot (x : Low) : Low := t.low (t.times t.rw₀ x.1) (t.times t.rr₀ x.2)

def spin (x : Low) : ℕ → Low
  | 0 => x
  | k+1 => t.rot (spin x k)

def part (x : t.Code) : Low := (x.1.val,x.2.1.val)

def pack (x : Low) (k : ℕ) : t.Code :=
  (⟨x.1%t.m,Nat.mod_lt _ t.pos⟩,⟨x.2%4,Nat.mod_lt _ (by decide)⟩,⟨k%4,Nat.mod_lt _ (by decide)⟩)

def prod (x y : t.Code) : t.Code :=
  let k := x.2.2.val + y.2.2.val
  let a := t.low (t.part x) (t.spin (t.part y) x.2.2.val)
  t.pack (t.low a (t.times t.last (k/4))) k

variable {G : Type} [Group G] (w r z : G)

def eval (x : Low) := w^x.1 * r^x.2

def read (x : t.Code) := eval w r (t.part x) * z^x.2.2.val

structure Laws : Prop where
  w_end : w^t.m = 1
  r_end : r^4 = 1
  swap : r*w = w*w^(4*t.κ)*r
  fix : Commute (w^(4*t.κ)) r
  turn_w : z*w*z⁻¹ = r^3 * w
  turn_r : z*r*z⁻¹ = r^3 * w^2 * (r^2)^t.γ * (w^4)^t.η
  turn_end : z^4 = eval w r t.last

namespace Laws

variable {t w r z} (l : t.Laws w r z)
include l

theorem swap_one (j : ℕ) : r^j*w = w*w^(4*t.κ*j)*r^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,ih,← mul_assoc,← mul_assoc,l.swap,mul_assoc (w*w^(4*t.κ)),pow_mul w (4*t.κ) j,
      ((l.fix.symm.pow_right j) : Commute r ((w^(4*t.κ))^j)).eq]
    rw [Nat.mul_succ,add_comm (4*t.κ*j)]
    simp only [pow_add,pow_mul,mul_assoc]

theorem swap_many (i j : ℕ) : r^j * w^i = w^(i+4*t.κ*j*i) * r^j := by
  have hh : SemiconjBy (r^j) w (w*w^(4*t.κ*j)) := l.swap_one j
  have he := (hh.pow_right i).eq
  rw [((Commute.refl w).pow_right _).mul_pow,← pow_mul,← pow_add] at he
  exact he

theorem eval_low (x y : Low) : eval w r (t.low x y) = eval w r x * eval w r y := by
  simp only [low,eval]
  rw [pow_eq_pow_of_modEq (Nat.mod_modEq _ _) l.w_end,
    pow_eq_pow_of_modEq (Nat.mod_modEq _ _) l.r_end,pow_add w,pow_add r]
  rw [mul_assoc (w^x.1) (r^x.2),← mul_assoc (r^x.2),l.swap_many]
  simp only [mul_assoc]

theorem eval_times (x : Low) (j : ℕ) : eval w r (t.times x j) = eval w r x ^ j := by
  induction j with
  | zero => simp [times,eval]
  | succ j ih => rw [times,l.eval_low,ih,pow_succ]

theorem eval_rot (x : Low) : eval w r (t.rot x) = z * eval w r x * z⁻¹ := by
  let g := MulAut.conj z
  have h₁ : eval w r t.rw₀ = g w := by
    rw [rw₀,l.eval_low,MulAut.conj_apply,l.turn_w]
    simp [eval]
  have h₂ : eval w r t.rr₀ = g r := by
    rw [rr₀,l.eval_low,l.eval_low,l.eval_low,MulAut.conj_apply,l.turn_r]
    simp [eval,pow_mul]
  change eval w r (t.rot x) = g (eval w r x)
  rw [rot,l.eval_low,l.eval_times,l.eval_times,h₁,h₂,← map_pow,← map_pow,← map_mul]
  rfl

theorem eval_spin (x : Low) (k : ℕ) : eval w r (t.spin x k) = z^k * eval w r x * (z^k)⁻¹ := by
  induction k with
  | zero => simp [spin]
  | succ k ih => rw [spin,l.eval_rot,ih,pow_succ']; group

theorem read_pack (x : Low) (k : ℕ) :
    t.read w r z (t.pack x k) = eval w r x * z^(k%4) := by
  simp only [read,part,pack,eval]
  rw [pow_eq_pow_of_modEq (Nat.mod_modEq _ _) l.w_end,
    pow_eq_pow_of_modEq (Nat.mod_modEq _ _) l.r_end]

theorem read_prod (x y : t.Code) : t.read w r z (t.prod x y) = t.read w r z x * t.read w r z y := by
  dsimp only [prod]
  rw [l.read_pack,l.eval_low,l.eval_low,l.eval_spin,l.eval_times,← l.turn_end,← pow_mul,
    mul_assoc _ (z ^ (4 * _)),← pow_add,Nat.div_add_mod]
  simp only [read,pow_add]
  group

end Laws
end Table
end Gruppen2048.Flat
