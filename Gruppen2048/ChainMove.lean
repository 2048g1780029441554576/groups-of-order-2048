module

public import Gruppen2048.ChainModel

/-! # Wechsel, die alle Schichten festhalten

`Model.equivOfShift` ist der allgemeine Wechsel v ↦ v·t^s(v)·f(v), n ↦ n·z^φ(n),
t ↦ t·z^ψ. Die Folgerungen verschieben `top` um φ∘form, um die Form der Wurzel,
um act·f und um Koränder. `Model.shear` ist der Wechsel v ↦ v·t^(2^h·m(v)).
Nur bei h = 0 (zwei Einsen hinter e) hat er den Zusatz τ·m.
-/

@[expose] public section

namespace Gruppen2048.Chain

variable {V K : Type} [AddCommGroup V] [AddCommGroup K]

namespace Datum

/-- Dieselben Daten mit neuer mittlerer Form und neuer oberster Funktion. -/
def change (D : Datum V K) (O : V →+ V →+ F2) (T : V → V → F2) : Datum V K :=
  { D with mid := O, top := T }

/-- Dieselben Daten mit neuer oberster Funktion. -/
def retop (D : Datum V K) (T : V → V → F2) : Datum V K := { D with top := T }

end Datum

namespace Model

variable {D : Datum V K} {h : ℕ}

theorem mul_a' (O : V →+ V →+ F2) (T : V → V → F2) (x y : Model (D.change O T) h) : (x*y).a =
    x.a + (D.eps x.v : ZMod (2^(h+3))) * y.a + (D.carry x.v y.v : ZMod (2^(h+3)))
      + ((2^(h+1) * up (O x.v y.v) : ℤ) : ZMod (2^(h+3)))
      + high h (D.tau x.v * low h y.a + D.act x.v y.k + T x.v y.v) := rfl

theorem high_twice (x : F2) : high h x + high h x = 0 := by
  rw [← high_add,CharTwo.add_self_eq_zero]; simp [high]

/-- Die Bedingung an einen Wechsel, der auf allen Schichten die Identität ist. -/
def Shift (D : Datum V K) (h : ℕ) (O : V →+ V →+ F2) (T : V → V → F2)
    (s : V → ZMod (2^(h+3))) (f : V →+ K) (φ : K →+ F2) (ψ : F2) : Prop :=
  ∀ u v, s u + (D.eps u : ZMod (2^(h+3))) * s v + ((2^(h+1) * up (O u v) : ℤ) : ZMod (2^(h+3)))
      + high h (D.tau u * low h (s v) + D.act u (f v) + T u v) =
    s (u+v) + ((2^(h+1) * up (D.mid u v) : ℤ) : ZMod (2^(h+3)))
      + high h (D.top u v + φ (D.form u v) + ψ * ((D.root u + D.sign u) * D.root v))

def shiftFun {O : V →+ V →+ F2} {T : V → V → F2} (s : V → ZMod (2^(h+3))) (f : V →+ K)
    (φ : K →+ F2) (ψ : F2) (x : Model D h) : Model (D.change O T) h :=
  ⟨x.a + s x.v + high h (φ x.k + ψ * low h x.a),x.k + f x.v,x.v⟩

theorem shiftFun_mul {O : V →+ V →+ F2} {T : V → V → F2} {s : V → ZMod (2^(h+3))} {f : V →+ K}
    {φ : K →+ F2} {ψ : F2} (hs : Shift D h O T s f φ ψ) (x y : Model D h) :
    shiftFun (O := O) (T := T) s f φ ψ (x*y) = shiftFun s f φ ψ x * shiftFun s f φ ψ y := by
  apply Model.ext
  · have hh := hs x.v y.v
    rw [mul_a']
    simp only [shiftFun,mul_k,mul_v,low_mul,map_add,low_high,add_zero,mul_add,high_add] at hh ⊢
    rw [mul_a]
    simp only [tail,high_add]
    have e1 := eps_high (D := D) (h := h) x.v (φ y.k)
    have e2 := eps_high (D := D) (h := h) x.v (ψ * low h y.a)
    linear_combination -hh - e1 - e2
  · simp only [shiftFun,mul_k,mul_v,map_add]
    change _ = x.k + f x.v + (y.k + f y.v) + D.form x.v y.v
    abel
  · rfl

theorem shiftFun_injective {O : V →+ V →+ F2} {T : V → V → F2} (s : V → ZMod (2^(h+3))) (f : V →+ K)
    (φ : K →+ F2) (ψ : F2) :
    Function.Injective (shiftFun (D := D) (O := O) (T := T) s f φ ψ) := by
  intro x y he
  have hv : x.v = y.v := by have := congrArg Model.v he; exact this
  have hk : x.k + f x.v = y.k + f y.v := by have := congrArg Model.k he; exact this
  have ha : x.a + s x.v + high h (φ x.k + ψ * low h x.a) =
    y.a + s y.v + high h (φ y.k + ψ * low h y.a) := by
    have := congrArg Model.a he; exact this
  rw [hv] at hk ha
  have hk := add_right_cancel hk
  rw [hk] at ha
  have hl := congrArg (low h) ha
  simp only [map_add,low_high,add_zero] at hl
  rw [add_right_cancel hl] at ha
  exact Model.ext (add_right_cancel (add_right_cancel ha)) hk hv

theorem shiftFun_surjective {O : V →+ V →+ F2} {T : V → V → F2} (s : V → ZMod (2^(h+3))) (f : V →+ K)
    (φ : K →+ F2) (ψ : F2) :
    Function.Surjective (shiftFun (D := D) (O := O) (T := T) s f φ ψ) := by
  intro y
  let k := y.k - f y.v
  let b := y.a - s y.v
  refine ⟨⟨b - high h (φ k + ψ * low h b),k,y.v⟩,Model.ext ?_ ?_ rfl⟩
  · simp only [shiftFun,map_sub,low_high,sub_zero]
    simp only [b]; ring
  · exact sub_add_cancel _ _

/-- Jede Lösung der Verschiebungsgleichung liefert einen Isomorphismus. -/
noncomputable def equivOfShift {O : V →+ V →+ F2} {T : V → V → F2} {s : V → ZMod (2^(h+3))}
    {f : V →+ K} {φ : K →+ F2} {ψ : F2} (hs : Shift D h O T s f φ ψ) :
    Model D h ≃* Model (D.change O T) h :=
  { Equiv.ofBijective (shiftFun s f φ ψ) ⟨shiftFun_injective s f φ ψ,shiftFun_surjective s f φ ψ⟩ with
    map_mul' := shiftFun_mul hs }

/-- Die zentralen Wechsel: `top` darf um φ∘form, die Wurzelform, act·f und einen
Korand verändert werden. Die Aussage gilt für jedes h. -/
theorem central_shift (h : ℕ) (w : V → F2) (f : V →+ K) (φ : K →+ F2) (ψ : F2) :
    Shift D h D.mid (fun u v => D.top u v + φ (D.form u v)
      + ψ * ((D.root u + D.sign u) * D.root v) + D.act u (f v) + (w u + w v + w (u+v)))
      (fun v => high h (w v)) f φ ψ := by
  intro u v
  have e := eps_high (D := D) (h := h) u (w v)
  have h1 := high_twice (h := h) (w u)
  have h2 := high_twice (h := h) (w v)
  have h3 := high_twice (h := h) (D.act u (f v))
  simp only [low_high,mul_zero,zero_add,high_add]
  linear_combination e + h1 + h2 + h3

/-- Der mittlere Wechsel v ↦ v·t^(2^h·m(v)). -/
theorem shear (h : ℕ) (m : V →+ F2) :
    Shift D h (D.mid + ((AddMonoidHom.mul.comp (m + D.sign)).compr₂ (AddMonoidHom.id F2)).compl₂ m)
      (fun u v => D.top u v + m u * m v * (1 + D.sign u)
        + D.mid u v * ((m u + D.sign u) * m v) + if h = 0 then D.tau u * m v else 0)
      (fun v => ((2^h * up (m v) : ℤ) : ZMod (2^(h+3)))) 0 0 0 := by
  intro u v
  have hl : low h ((2^h * up (m v) : ℤ) : ZMod (2^(h+3))) = if h = 0 then m v else 0 := by
    rw [map_intCast,Int.cast_mul,up_cast,Int.cast_pow]
    have : ((2:ℤ) : F2) = 0 := by decide
    rw [this]
    split
    · next h0 => rw [h0,pow_zero,one_mul]
    · next h0 => rw [zero_pow h0,zero_mul]
  have hO : (D.mid + ((AddMonoidHom.mul.comp (m + D.sign)).compr₂ (AddMonoidHom.id F2)).compl₂ m) u v =
      D.mid u v + (m u + D.sign u) * m v := rfl
  have key : (2^h * up (m u) + D.eps u * (2^h * up (m v)) +
      2^(h+1) * up (D.mid u v + (m u + D.sign u) * m v) : ℤ) =
      2^h * up (m (u+v)) + 2^(h+1) * up (D.mid u v) +
      2^(h+2) * (up (m u) * up (m v) * (1 - up (D.sign u))
        - up (D.mid u v) * up ((m u + D.sign u) * m v)) := by
    simp only [map_add,up_add,up_mul,Datum.eps,pow_succ]
    ring
  have hc : ((up (m u) * up (m v) * (1 - up (D.sign u))
      - up (D.mid u v) * up ((m u + D.sign u) * m v) : ℤ) : F2) =
      m u * m v * (1 + D.sign u) + D.mid u v * ((m u + D.sign u) * m v) := by
    simp only [Int.cast_sub,Int.cast_mul,up_cast,Int.cast_one,CharTwo.sub_eq_add]
  have hk := congrArg (fun n : ℤ => (n : ZMod (2^(h+3)))) key
  simp only [Int.cast_add] at hk
  rw [high_int,hc] at hk
  rw [hO,hl]
  simp only [AddMonoidHom.zero_apply,map_zero,zero_mul,add_zero,mul_ite,mul_zero,high_add] at hk ⊢
  have h1 := high_twice (h := h) (m u * m v * (1 + D.sign u))
  have h2 := high_twice (h := h) (D.mid u v * ((m u + D.sign u) * m v))
  have h3 := high_twice (h := h) (if h = 0 then D.tau u * m v else 0)
  push_cast at hk ⊢
  linear_combination hk + h1 + h2 + h3

end Model

end Gruppen2048.Chain
