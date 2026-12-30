module

public import Gruppen2048.ChainMove
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.RingTheory.Coprime.Lemmas

/-! # Isomorphiedaten ohne Schwanzlänge

`Link D D'` beschreibt einen Isomorphismus der Modelle, der die Frattinigruppe
erhält. In den Bedingungen kommt h nicht vor. Für jedes h macht `Link.equiv` daraus
einen Isomorphismus. Der Schalter e = `tw h` unterscheidet nur h = 0 (zwei Einsen) von h ≥ 1.
-/

@[expose] public section

namespace Gruppen2048.Chain

variable {V K : Type} [AddCommGroup V] [AddCommGroup K]

/-- Der Zusatz in der obersten Schicht tritt nur bei h = 0 auf. -/
def tw (h : ℕ) : F2 := if h = 0 then 1 else 0

structure Link (e : F2) (D D' : Datum V K) where
  g : V →+ V
  g_injective : Function.Injective g
  phi : K →+ K
  phi_injective : Function.Injective phi
  psi : K →+ F2
  bend : F2 →+ K
  power : ℤ
  power_odd : (power : F2) = 1
  whole : V → ℤ
  half : V →+ F2
  quarter : V → ℤ
  shift : V → K
  sign : ∀ v, D'.sign (g v) = D.sign v
  act : ∀ v k, D'.act (g v) (phi k) = D.act v k
  tau : ∀ v x, D'.tau (g v) * x + D'.act (g v) (bend x) = D.tau v * x
  form : ∀ u v, shift u + shift v + D'.form (g u) (g v) =
    bend ((D.root u + D.sign u) * D.root v) + phi (D.form u v) + shift (u+v)
  exact : ∀ u v, whole u + D.eps u * whole v + D'.carry (g u) (g v) =
    power * D.carry u v + whole (u+v)
  close : ∀ u v, (4 : ℤ) ∣ up (half u) * up (half v) - up (D.sign u) * up (half v)
    + quarter u + D.eps u * quarter v - quarter (u+v)
    + up (D'.mid (g u) (g v)) - power * up (D.mid u v)
    + 2 * up (D'.tau (g u) * ((whole v : F2) + e * half v) + D'.act (g u) (shift v) + D'.top (g u) (g v)
      + D.top u v + psi (D.form u v))

namespace Model

variable {D D' : Datum V K} {h : ℕ}

theorem odd_high {R : ℤ} (hR : (R : F2) = 1) (x : F2) :
    (R : ZMod (2^(h+3))) * high h x = high h x := by
  have : (R : ZMod (2^(h+3))) * high h x = ((2^(h+2) * (R * up x) : ℤ) : ZMod (2^(h+3))) := by
    unfold high; push_cast; ring
  rw [this,high_int]; congr 1
  rw [Int.cast_mul,up_cast,hR,one_mul]

theorem eps_eq {u v : V} (e : D'.sign v = D.sign u) : D'.eps v = D.eps u := by
  simp only [Datum.eps,e]

/-- Teilbarkeit durch vier in den beiden obersten Schichten. -/
theorem scale_zero (n : ℤ) :
    ((2^(h+1) * n : ℤ) : ZMod (2^(h+3))) = 0 ↔ (4 : ℤ) ∣ n := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [show (2:ℤ)^(h+3) = 2^(h+1)*4 by ring]
  exact mul_dvd_mul_iff_left (pow_ne_zero _ (by decide))

theorem half_boundary (m : V →+ F2) (u v : V) :
    up (m u) + D.eps u * up (m v) - up (m (u+v)) =
      2 * (up (m u) * up (m v) - up (D.sign u) * up (m v)) := by
  simp only [map_add,up_add,up_mul,Datum.eps]; ring

end Model

namespace Link

open Model (low high)

variable {D D' : Datum V K} {e : F2} (L : Link e D D') (h : ℕ)

def lift (v : V) : ℤ := L.whole v + 2^h * up (L.half v) + 2^(h+1) * L.quarter v

theorem lift_low (hh : e = tw h) (v : V) :
    ((L.lift h v : ℤ) : F2) = (L.whole v : F2) + e * L.half v := by
  have hp : (0 : F2)^h = e := by
    rw [hh,tw]
    split
    · next h0 => rw [h0,pow_zero]
    · next h0 => rw [zero_pow h0]
  unfold lift
  have : ((2:ℤ) : F2) = 0 := by decide
  rw [Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,this,
    zero_pow (n := h+1) (by omega),zero_mul,add_zero,up_cast,hp]

/-- Der ganze Abschluss in der zyklischen Gruppe folgt aus `exact` und `close`. -/
theorem lift_close (u v : V) :
    ((L.lift h u : ℤ) : ZMod (2^(h+3))) + (D.eps u : ZMod (2^(h+3))) * (L.lift h v : ℤ)
      + (D'.carry (L.g u) (L.g v) : ZMod (2^(h+3)))
      + ((2^(h+1) * up (D'.mid (L.g u) (L.g v)) : ℤ) : ZMod (2^(h+3)))
      + high h (D'.tau (L.g u) * ((L.whole v : F2) + e * L.half v) + D'.act (L.g u) (L.shift v)
        + D'.top (L.g u) (L.g v) + D.top u v + L.psi (D.form u v)) =
    (L.power : ZMod (2^(h+3))) * ((D.carry u v : ZMod (2^(h+3)))
      + ((2^(h+1) * up (D.mid u v) : ℤ) : ZMod (2^(h+3)))) + (L.lift h (u+v) : ℤ) := by
  have hc := (Model.scale_zero (h := h) _).mpr (L.close u v)
  have he := L.exact u v
  have hm := Model.half_boundary (D := D) L.half u v
  rw [← sub_eq_zero]
  rw [← hc]
  unfold Model.high lift
  rw [← sub_eq_zero]
  have : ∀ a : ℤ, a = 0 → ((a : ℤ) : ZMod (2^(h+3))) = 0 := by intro a ha; rw [ha,Int.cast_zero]
  have key := this ((L.whole u + D.eps u * L.whole v + D'.carry (L.g u) (L.g v)
      - (L.power * D.carry u v + L.whole (u+v)))
    + 2^h * (up (L.half u) + D.eps u * up (L.half v) - up (L.half (u+v))
      - 2 * (up (L.half u) * up (L.half v) - up (D.sign u) * up (L.half v))))
    (by rw [he,hm]; ring)
  rw [← key]
  push_cast
  ring

def map (x : Model D h) : Model D' h where
  a := (L.power : ZMod (2^(h+3))) * x.a + high h (L.psi x.k) + (L.lift h x.v : ℤ)
  k := L.bend (low h x.a) + L.phi x.k + L.shift x.v
  v := L.g x.v

theorem map_mul (hh : e = tw h) (x y : Model D h) : L.map h (x*y) = L.map h x * L.map h y := by
  apply Model.ext
  · have hc := L.lift_close h x.v y.v
    rw [Model.mul_a]
    simp only [map,Model.mul_a,Model.mul_k,Model.mul_v,Model.tail,Model.eps_eq (L.sign x.v)]
    have hl : low h ((L.power : ZMod (2^(h+3))) * y.a + high h (L.psi y.k) + (L.lift h y.v : ℤ)) =
        low h y.a + ((L.whole y.v : F2) + e * L.half y.v) := by
      rw [map_add,map_add,_root_.map_mul,map_intCast,map_intCast,Model.low_high,L.power_odd,
        L.lift_low h hh,one_mul,add_zero]
    rw [hl]
    have ht := L.tau x.v (low h y.a)
    have ha := L.act x.v y.k
    have hz : high h (D'.tau (L.g x.v) * (low h y.a + ((L.whole y.v : F2) + e * L.half y.v))
        + D'.act (L.g x.v) (L.bend (low h y.a) + L.phi y.k + L.shift y.v)
        + D'.top (L.g x.v) (L.g y.v)) =
        high h (D'.tau (L.g x.v) * ((L.whole y.v : F2) + e * L.half y.v) + D'.act (L.g x.v) (L.shift y.v)
          + D'.top (L.g x.v) (L.g y.v) + D.top x.v y.v + L.psi (D.form x.v y.v))
        + high h (D.tau x.v * low h y.a + D.act x.v y.k + D.top x.v y.v)
        + high h (L.psi (D.form x.v y.v)) := by
      rw [← Model.high_add,← Model.high_add]; congr 1
      simp only [map_add,ha]
      have two : (2 : F2) = 0 := by decide
      linear_combination ht - (D.top x.v y.v + L.psi (D.form x.v y.v)) * two
    rw [hz]
    have hp := Model.odd_high (h := h) L.power_odd
      (D.tau x.v * low h y.a + D.act x.v y.k + D.top x.v y.v)
    have he := Model.eps_high (D := D) (h := h) x.v (L.psi y.k)
    simp only [map_add,Model.high_add] at hc hp ⊢
    linear_combination hp - hc - he
  · have hf := L.form x.v y.v
    simp only [map,Model.mul_k,Model.mul_v,Model.low_mul,map_add] at hf ⊢
    calc _ = L.bend (low h x.a) + L.bend (low h y.a) + L.phi x.k + L.phi y.k
          + (L.bend ((D.root x.v + D.sign x.v) * D.root y.v) + L.phi (D.form x.v y.v)
            + L.shift (x.v+y.v)) := by abel
      _ = _ := by rw [← hf]; abel
  · simp only [map,Model.mul_v,map_add]

theorem map_injective : Function.Injective (L.map h) := by
  intro x y e
  have hv : L.g x.v = L.g y.v := by have := congrArg Model.v e; exact this
  have hv := L.g_injective hv
  have hk : L.bend (low h x.a) + L.phi x.k + L.shift x.v =
      L.bend (low h y.a) + L.phi y.k + L.shift y.v := by have := congrArg Model.k e; exact this
  have ha : (L.power : ZMod (2^(h+3))) * x.a + high h (L.psi x.k) + (L.lift h x.v : ℤ) =
      (L.power : ZMod (2^(h+3))) * y.a + high h (L.psi y.k) + (L.lift h y.v : ℤ) := by
    have := congrArg Model.a e; exact this
  rw [hv] at hk ha
  have hk := add_right_cancel hk
  have ha := add_right_cancel ha
  have hl := congrArg (low h) ha
  simp only [map_add,_root_.map_mul,map_intCast,Model.low_high,L.power_odd,one_mul,add_zero] at hl
  rw [hl] at hk
  have hk := L.phi_injective (add_left_cancel hk)
  rw [hk] at ha
  have ha := add_right_cancel ha
  have hu : IsUnit (L.power : ZMod (2^(h+3))) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime]
    have ho : ¬ (2:ℤ) ∣ L.power := by
      rintro ⟨c,hc⟩
      have := L.power_odd
      rw [hc,Int.cast_mul,show ((2:ℤ) : F2) = 0 by decide,zero_mul] at this
      exact absurd this (by decide)
    push_cast
    have : L.power = 2*(L.power/2)+1 := by omega
    exact IsCoprime.pow_left ⟨-(L.power/2),1,by linear_combination this⟩
  exact Model.ext (hu.mul_left_cancel ha) hk hv

theorem finite_model [Finite V] [Finite K] : Finite (Model D h) :=
  Finite.of_injective (fun x : Model D h => (x.a,x.k,x.v)) (by
    intro x y e
    simp only [Prod.mk.injEq] at e
    exact Model.ext e.1 e.2.1 e.2.2)

/-- Der Isomorphismus zu einem Link, für jedes h ≥ 1. -/
noncomputable def equiv [Finite V] [Finite K] (hh : e = tw h) : Model D h ≃* Model D' h :=
  { Equiv.ofBijective (L.map h) (by
      have := finite_model (D := D) h
      have := finite_model (D := D') h
      let e : Model D h ≃ Model D' h :=
        { toFun := fun x => ⟨x.a,x.k,x.v⟩
          invFun := fun x => ⟨x.a,x.k,x.v⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (Nat.bijective_iff_injective_and_card _).mpr ⟨L.map_injective h,Nat.card_congr e⟩) with
    map_mul' := L.map_mul h hh }

theorem equiv_v [Finite V] [Finite K] (hh : e = tw h) (x : Model D h) :
    (L.equiv h hh x).v = L.g x.v := rfl

end Link

end Gruppen2048.Chain
