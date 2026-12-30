module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel

/-! # Ein Gruppenmodell für jede Schwanzlänge

Die Frattinigruppe ist ℤ/2^(h+1) × K. Die einzige Bedingung an die Daten,
`Datum.Closed`, ist eine Gleichung über 𝔽₂, in der h nicht vorkommt. Dieselben
Daten liefern deshalb für jedes h ≥ 2 eine Gruppe.
-/

@[expose] public section

namespace Gruppen2048.Chain

abbrev F2 := ZMod 2

/-- Die ganze Zahl 0 oder 1 zu einem Element von 𝔽₂. -/
def up (x : F2) : ℤ := x.val

theorem up_add (x y : F2) : up (x+y) = up x + up y - 2 * up (x*y) := by
  revert x y; decide

theorem up_mul (x y : F2) : up (x*y) = up x * up y := by revert x y; decide

@[simp] theorem up_zero : up 0 = 0 := rfl

theorem up_cast (x : F2) : ((up x : ℤ) : F2) = x := by revert x; decide

/-- Lineare Daten einer Gruppe mit zyklischem Schwanz. -/
structure Datum (V K : Type) [AddCommGroup V] [AddCommGroup K] where
  sign : V →+ F2
  root : V →+ F2
  tau : V →+ F2
  mid : V →+ V →+ F2
  act : V →+ K →+ F2
  form : V →+ V →+ K
  top : V → V → F2

namespace Datum

variable {V K : Type} [AddCommGroup V] [AddCommGroup K] (D : Datum V K)

/-- Das Vorzeichen, mit dem u auf der zyklischen Gruppe wirkt. -/
def eps (u : V) : ℤ := 1 - 2 * up (D.sign u)

/-- Der Übertrag in der Diedergruppe. -/
def carry (u v : V) : ℤ :=
  up (D.root u * D.root v) * (1 - up (D.sign u)) - up (D.sign u) * (1 - up (D.root u)) * up (D.root v)

theorem two_carry (u v : V) :
    2 * D.carry u v = up (D.root u) + D.eps u * up (D.root v) - up (D.root (u+v)) := by
  simp only [carry,eps,map_add]
  generalize D.root u = a; generalize D.root v = b; generalize D.sign u = c
  revert a b c; decide

theorem carry_cast (u v : V) :
    ((D.carry u v : ℤ) : F2) = (D.root u + D.sign u) * D.root v := by
  simp only [carry]
  generalize D.root u = a; generalize D.root v = b; generalize D.sign u = c
  revert a b c; decide

theorem eps_add (u v : V) : D.eps (u+v) = D.eps u * D.eps v := by
  simp only [eps,map_add]
  generalize D.sign u = a; generalize D.sign v = b
  revert a b; decide

theorem carry_assoc (u v w : V) :
    D.carry u v + D.carry (u+v) w = D.eps u * D.carry v w + D.carry u (v+w) := by
  have h1 := D.two_carry u v
  have h2 := D.two_carry (u+v) w
  have h3 := D.two_carry v w
  have h4 := D.two_carry u (v+w)
  rw [D.eps_add] at h2
  rw [← add_assoc] at h4
  have : 2 * (D.carry u v + D.carry (u+v) w) = 2 * (D.eps u * D.carry v w + D.carry u (v+w)) := by
    linear_combination h1 + h2 - D.eps u * h3 - h4
  omega

/-- Die von h unabhängige Bedingung. -/
structure Closed : Prop where
  left : ∀ v, D.top 0 v = 0
  right : ∀ v, D.top v 0 = 0
  cocycle : ∀ u v w, D.top u v + D.top (u+v) w + D.top v w + D.top u (v+w) =
    D.sign u * D.mid v w + D.mid u w * D.mid v w + D.mid u v * D.mid u w
      + D.tau u * ((D.root v + D.sign v) * D.root w) + D.act u (D.form v w)

/-- Der Rand von `mid` nach dem Anheben zu ganzen Zahlen. -/
theorem mid_boundary (u v w : V) :
    up (D.mid u v) + up (D.mid (u+v) w) - D.eps u * up (D.mid v w) - up (D.mid u (v+w)) =
      2 * (up (D.sign u) * up (D.mid v w) - up (D.mid u w) * up (D.mid v w)
        + up (D.mid u v) * up (D.mid u w)) := by
  simp only [map_add,AddMonoidHom.add_apply,up_add,up_mul,eps]
  ring

end Datum

/-- Elemente des Modells: Exponent von t, Anteil in K, Klasse in V. -/
@[ext] structure Model {V K : Type} [AddCommGroup V] [AddCommGroup K] (D : Datum V K) (h : ℕ) where
  a : ZMod (2^(h+3))
  k : K
  v : V

namespace Model

variable {V K : Type} [AddCommGroup V] [AddCommGroup K] {D : Datum V K} {h : ℕ}

/-- Reduktion des Exponenten modulo zwei. -/
def low (h : ℕ) : ZMod (2^(h+3)) →+* F2 :=
  ZMod.castHom (dvd_pow_self 2 (by omega)) F2

/-- Das zentrale Element der Ordnung zwei. -/
def high (h : ℕ) (x : F2) : ZMod (2^(h+3)) := ((2^(h+2) * up x : ℤ) : ZMod (2^(h+3)))

theorem high_int (h : ℕ) (n : ℤ) : ((2^(h+2) * n : ℤ) : ZMod (2^(h+3))) = high h (n : F2) := by
  unfold high
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have : (2:ℤ) ∣ n - up (n : F2) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n - up (n : F2)) 2).mp (by
      rw [Int.cast_sub,up_cast,sub_self])
    exact_mod_cast this
  obtain ⟨c,hc⟩ := this
  refine ⟨c,?_⟩
  push_cast
  rw [← mul_sub,hc]; ring

theorem high_add (x y : F2) : high h (x+y) = high h x + high h y := by
  have hx := high_int h (up x + up y)
  rw [Int.cast_add,up_cast,up_cast] at hx
  rw [← hx]; unfold high; push_cast; ring

theorem low_high (x : F2) : low h (high h x) = 0 := by
  unfold high
  rw [map_intCast,Int.cast_mul,Int.cast_pow]
  have : ((2:ℤ) : F2) = 0 := by decide
  rw [this,zero_pow (by omega),zero_mul]

theorem eps_high (u : V) (x : F2) : (D.eps u : ZMod (2^(h+3))) * high h x = high h x := by
  have : (D.eps u : ZMod (2^(h+3))) * high h x = ((2^(h+2) * (D.eps u * up x) : ℤ) : ZMod (2^(h+3))) := by
    unfold high; push_cast; ring
  rw [this,high_int]
  congr 1
  rw [Int.cast_mul,up_cast]
  have : ((D.eps u : ℤ) : F2) = 1 := by
    unfold Datum.eps
    generalize D.sign u = c
    revert c; decide
  rw [this,one_mul]

/-- Der von den K-Koordinaten und den Paritäten abhängige zentrale Anteil. -/
def tail (D : Datum V K) (x y : Model D h) : F2 :=
  D.tau x.v * low h y.a + D.act x.v y.k + D.top x.v y.v

instance : Mul (Model D h) where
  mul x y := {
    a := x.a + (D.eps x.v : ZMod (2^(h+3))) * y.a + (D.carry x.v y.v : ZMod (2^(h+3)))
      + ((2^(h+1) * up (D.mid x.v y.v) : ℤ) : ZMod (2^(h+3))) + high h (tail D x y)
    k := x.k + y.k + D.form x.v y.v
    v := x.v + y.v }

theorem mul_a (x y : Model D h) : (x*y).a =
    x.a + (D.eps x.v : ZMod (2^(h+3))) * y.a + (D.carry x.v y.v : ZMod (2^(h+3)))
      + ((2^(h+1) * up (D.mid x.v y.v) : ℤ) : ZMod (2^(h+3))) + high h (tail D x y) := rfl
@[simp] theorem mul_k (x y : Model D h) : (x*y).k = x.k + y.k + D.form x.v y.v := rfl
@[simp] theorem mul_v (x y : Model D h) : (x*y).v = x.v + y.v := rfl

theorem low_mul (x y : Model D h) :
    low h (x*y).a = low h x.a + low h y.a + (D.root x.v + D.sign x.v) * D.root y.v := by
  rw [mul_a]
  simp only [map_add,map_mul,map_intCast,low_high,D.carry_cast]
  have h1 : ((D.eps x.v : ℤ) : F2) = 1 := by
    unfold Datum.eps
    generalize D.sign x.v = c
    revert c; decide
  have h2 : ((2^(h+1) * up (D.mid x.v y.v) : ℤ) : F2) = 0 := by
    rw [Int.cast_mul,Int.cast_pow]
    have : ((2:ℤ) : F2) = 0 := by decide
    rw [this,zero_pow (by omega),zero_mul]
  rw [h1,h2]; ring

theorem mul_assoc' (hD : D.Closed) (x y z : Model D h) : x*y*z = x*(y*z) := by
  apply Model.ext
  · have hc := congrArg (fun n : ℤ => (n : ZMod (2^(h+3)))) (D.carry_assoc x.v y.v z.v)
    have hm := congrArg (fun n : ℤ => ((2^(h+1) * n : ℤ) : ZMod (2^(h+3))))
      (D.mid_boundary x.v y.v z.v)
    have hz : ((2^(h+1) * (2 * (up (D.sign x.v) * up (D.mid y.v z.v)
          - up (D.mid x.v z.v) * up (D.mid y.v z.v)
          + up (D.mid x.v y.v) * up (D.mid x.v z.v))) : ℤ) : ZMod (2^(h+3))) =
        high h (D.sign x.v * D.mid y.v z.v + D.mid x.v z.v * D.mid y.v z.v
          + D.mid x.v y.v * D.mid x.v z.v) := by
      rw [← mul_assoc,← pow_succ,high_int]
      congr 1
      simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,up_cast]
      rw [CharTwo.sub_eq_add]
    have ht : high h (tail D x y) + high h (tail D (x*y) z) =
        high h (tail D y z) + high h (tail D x (y*z)) +
          high h (D.sign x.v * D.mid y.v z.v + D.mid x.v z.v * D.mid y.v z.v
          + D.mid x.v y.v * D.mid x.v z.v) := by
      rw [← high_add,← high_add,← high_add]
      congr 1
      have hh := hD.cocycle x.v y.v z.v
      simp only [tail,low_mul,mul_v,mul_k,map_add,AddMonoidHom.add_apply]
      generalize D.sign x.v * D.mid y.v z.v + D.mid x.v z.v * D.mid y.v z.v
        + D.mid x.v y.v * D.mid x.v z.v = X at *
      have two : (2 : F2) = 0 := by decide
      linear_combination hh - (D.top y.v z.v + D.top x.v (y.v+z.v)) * two
    have he := eps_high (D := D) (h := h) x.v (tail D y z)
    have hX : ∀ X : F2, high h X + high h X = 0 := fun X => by
      rw [← high_add,CharTwo.add_self_eq_zero]; simp [high]
    have hX := hX (D.sign x.v * D.mid y.v z.v + D.mid x.v z.v * D.mid y.v z.v
          + D.mid x.v y.v * D.mid x.v z.v)
    rw [mul_a,mul_a,mul_a x (y*z),mul_a y z]
    simp only [mul_v]
    push_cast at hc hm hz ⊢
    rw [D.eps_add]
    push_cast
    linear_combination hc + hm + hz + ht - he + hX
  · simp only [mul_k,mul_v,map_add,AddMonoidHom.add_apply]; abel
  · simp only [mul_v]; abel

theorem eps_zero : D.eps 0 = 1 := by simp [Datum.eps]

/-- Dieselben Daten ergeben für jedes h eine Gruppe. -/
@[implicit_reducible] def group (hD : D.Closed) (h : ℕ) : Group (Model D h) :=
  letI : One (Model D h) := ⟨⟨0,0,0⟩⟩
  letI : Inv (Model D h) := ⟨fun x => {
    a := -((D.eps (-x.v) : ZMod (2^(h+3))) * x.a + (D.carry (-x.v) x.v : ZMod (2^(h+3)))
      + ((2^(h+1) * up (D.mid (-x.v) x.v) : ℤ) : ZMod (2^(h+3)))
      + high h (D.tau (-x.v) * low h x.a + D.act (-x.v) x.k + D.top (-x.v) x.v))
    k := -x.k - D.form (-x.v) x.v
    v := -x.v }⟩
  Group.ofLeftAxioms (mul_assoc' hD)
    (fun x => by
      apply Model.ext
      · change (0 : ZMod (2^(h+3))) + (D.eps 0 : ZMod (2^(h+3))) * x.a + (D.carry 0 x.v : ZMod (2^(h+3)))
          + ((2^(h+1) * up (D.mid 0 x.v) : ℤ) : ZMod (2^(h+3)))
          + high h (D.tau 0 * low h x.a + D.act 0 x.k + D.top 0 x.v) = x.a
        simp [eps_zero,Datum.carry,hD.left,high]
      · change (0 : K) + x.k + D.form 0 x.v = x.k
        simp
      · exact zero_add x.v)
    (fun x => by
      apply Model.ext
      · change -(_) + (D.eps (-x.v) : ZMod (2^(h+3))) * x.a + (D.carry (-x.v) x.v : ZMod (2^(h+3)))
          + ((2^(h+1) * up (D.mid (-x.v) x.v) : ℤ) : ZMod (2^(h+3)))
          + high h (D.tau (-x.v) * low h x.a + D.act (-x.v) x.k + D.top (-x.v) x.v) = 0
        ring
      · change -x.k - D.form (-x.v) x.v + x.k + D.form (-x.v) x.v = 0
        abel
      · exact neg_add_cancel x.v)

end Model

end Gruppen2048.Chain
