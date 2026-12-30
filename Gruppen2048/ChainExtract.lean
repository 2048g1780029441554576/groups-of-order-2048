module

public import Gruppen2048.ChainExact

/-! # Jeder Isomorphismus der Modelle kommt von einem Link

Zusammen mit `Link.equiv` ist damit die Isomorphie der Modelle für h ≥ 1 von h
unabhängig (`iso_iff_link`).
-/

@[expose] public section

namespace Gruppen2048.Chain

variable {V K : Type} [AddCommGroup V] [AddCommGroup K]

namespace Extract

open Model (low high)

variable {D D' : Datum V K} {h : ℕ}

theorem low_cast (n : ℤ) : low h ((n : ℤ) : ZMod (2^(h+3))) = (n : F2) := map_intCast _ _

theorem high_injective : Function.Injective (high h) := by
  intro x y e
  have h1 : high h (x+y) = 0 := by
    rw [Model.high_add,e,Model.high_twice]
  unfold high at h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  push_cast at h1
  rw [show (2:ℤ)^(h+3) = 2^(h+2)*2 by ring] at h1
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero _ (by decide))).mp h1
  clear e h1
  revert x y; decide

theorem high_of_double {b : ZMod (2^(h+3))} (hb : b+b=0) : ∃ x, b = high h x := by
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective b
  rw [← Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd] at hb
  push_cast at hb
  rw [show (2:ℤ)^(h+3) = 2*2^(h+2) by ring,← two_mul] at hb
  obtain ⟨c,rfl⟩ := (mul_dvd_mul_iff_left (by decide)).mp hb
  exact ⟨c,Model.high_int h c⟩

theorem double_of_low {b : ZMod (2^(h+3))} (hb : low h b = 0) : ∃ c, b = c+c := by
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective b
  rw [low_cast] at hb
  obtain ⟨c,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp hb
  exact ⟨(c : ℤ),by push_cast; ring⟩

/-- Rechenregel, wenn der linke Faktor in der Frattinigruppe liegt. -/
theorem flat_mul (hD : D.Closed) (a : ZMod (2^(h+3))) (k : K) (y : Model D h) :
    (⟨a,k,0⟩ : Model D h) * y = ⟨a+y.a,k+y.k,y.v⟩ := by
  apply Model.ext
  · rw [Model.mul_a]
    simp [Model.tail,Model.eps_zero,Datum.carry,hD.left,high]
  · simp
  · simp

theorem act_right (hD : D.Closed) (v : V) (a : ZMod (2^(h+3))) (k : K) :
    (⟨0,0,v⟩ : Model D h) * ⟨a,k,0⟩ =
      ⟨(D.eps v : ZMod (2^(h+3))) * a + high h (D.tau v * low h a + D.act v k),k,v⟩ := by
  apply Model.ext
  · rw [Model.mul_a]
    simp [Model.tail,Datum.carry,hD.right]
  · simp
  · simp

theorem lifts_mul (u v : V) : (⟨0,0,u⟩ : Model D h) * ⟨0,0,v⟩ =
    ⟨(D.carry u v : ZMod (2^(h+3))) + ((2^(h+1) * up (D.mid u v) : ℤ) : ZMod (2^(h+3)))
      + high h (D.top u v),D.form u v,u+v⟩ := by
  apply Model.ext
  · rw [Model.mul_a]; simp [Model.tail]
  · simp
  · rfl

/-- Aus einem Isomorphismus, der die Frattinigruppe erhält, entsteht ein Link. -/
theorem exists_link (hD : D.Closed) (hD' : D'.Closed) (hV : ∀ v : V, v+v=0)
    (hK : ∀ k : K, k+k=0) (F : Model D h ≃* Model D' h) (hF : ∀ x, (F x).v = 0 ↔ x.v = 0) :
    ∃ L : Link (tw h) D D', ∀ x, (F x).v = L.g x.v := by
  -- Zerlegung der Abbildung
  have split : ∀ (a : ZMod (2^(h+3))) (k : K) (v : V),
      (⟨a,k,v⟩ : Model D h) = ⟨a,k,0⟩ * ⟨0,0,v⟩ := by
    intro a k v; rw [flat_mul hD]; simp
  have flat : ∀ a k, F ⟨a,k,0⟩ = ⟨(F ⟨a,k,0⟩).a,(F ⟨a,k,0⟩).k,0⟩ := by
    intro a k
    exact Model.ext rfl rfl ((hF _).mpr rfl)
  have flat_add : ∀ a k b l, F ⟨a+b,k+l,0⟩ =
      ⟨(F ⟨a,k,0⟩).a+(F ⟨b,l,0⟩).a,(F ⟨a,k,0⟩).k+(F ⟨b,l,0⟩).k,0⟩ := by
    intro a k b l
    have e : (⟨a+b,k+l,0⟩ : Model D h) = ⟨a,k,0⟩ * ⟨b,l,0⟩ := by rw [flat_mul hD]
    rw [e,map_mul,flat a k,flat b l,flat_mul hD']
  let g : V →+ V := AddMonoidHom.mk' (fun v => (F ⟨0,0,v⟩).v) (by
    intro u v
    have h1 := congrArg Model.v (congrArg F (lifts_mul (D := D) (h := h) u v))
    rw [map_mul,split _ _ (u+v),map_mul,flat,flat_mul hD'] at h1
    exact h1.symm)
  have g_inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact (hF ⟨0,0,v⟩).mp hv
  let alpha : ZMod (2^(h+3)) →+ ZMod (2^(h+3)) := AddMonoidHom.mk' (fun a => (F ⟨a,0,0⟩).a) (by
    intro a b
    have := congrArg Model.a (flat_add a 0 b 0)
    rw [add_zero] at this; exact this)
  let beta : ZMod (2^(h+3)) →+ K := AddMonoidHom.mk' (fun a => (F ⟨a,0,0⟩).k) (by
    intro a b
    have := congrArg Model.k (flat_add a 0 b 0)
    rw [add_zero] at this; exact this)
  let phi : K →+ K := AddMonoidHom.mk' (fun k => (F ⟨0,k,0⟩).k) (by
    intro k l
    have := congrArg Model.k (flat_add 0 k 0 l)
    rw [add_zero] at this; exact this)
  let rho : K →+ ZMod (2^(h+3)) := AddMonoidHom.mk' (fun k => (F ⟨0,k,0⟩).a) (by
    intro k l
    have := congrArg Model.a (flat_add 0 k 0 l)
    rw [add_zero] at this; exact this)
  have hrho : ∀ k, ∃ x, rho k = high h x := fun k => high_of_double (by
    rw [← map_add,hK,map_zero])
  choose p hp using hrho
  let psi : K →+ F2 := AddMonoidHom.mk' p (by
    intro k l
    apply high_injective (h := h)
    rw [← hp,map_add,Model.high_add,hp,hp])
  obtain ⟨R,hR⟩ := ZMod.intCast_surjective (alpha 1)
  have halpha : ∀ a, alpha a = (R : ZMod (2^(h+3))) * a := by
    intro a
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective a
    have := map_zsmul alpha n 1
    rw [zsmul_eq_mul,zsmul_eq_mul,mul_one] at this
    rw [this,hR,mul_comm]
  have hbeta2 : ∀ a, low h a = 0 → beta a = 0 := by
    intro a ha
    obtain ⟨c,rfl⟩ := double_of_low ha
    rw [map_add,hK]
  let bend : F2 →+ K := AddMonoidHom.mk' (fun x => beta (up x : ℤ)) (by
    intro x y
    rw [← map_add]
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hbeta2
    rw [map_sub,map_add,low_cast,low_cast,low_cast,up_cast,up_cast,up_cast,sub_self])
  have hbeta : ∀ a, beta a = bend (low h a) := by
    intro a
    apply sub_eq_zero.mp
    change beta a - beta (up (low h a) : ℤ) = 0
    rw [← map_sub]
    apply hbeta2
    rw [map_sub,low_cast,up_cast,sub_self]
  have hflat : ∀ a k, F ⟨a,k,0⟩ =
      ⟨(R : ZMod (2^(h+3))) * a + high h (psi k),bend (low h a) + phi k,0⟩ := by
    intro a k
    have := flat_add a 0 0 k
    rw [add_zero,zero_add] at this
    rw [this]
    apply Model.ext
    · change alpha a + rho k = _
      rw [halpha,hp]; rfl
    · change beta a + phi k = _
      rw [hbeta]
    · rfl
  have hone : low h 1 = 1 := map_one _
  have hRodd : (R : F2) = 1 := by
    have dich : ∀ a : F2, a = 0 ∨ a = 1 := by decide
    refine (dich _).resolve_left (fun h0 => ?_)
    have e1 : F ⟨high h 1,0,0⟩ = F ⟨0,0,0⟩ := by
      rw [hflat,hflat,Model.low_high,map_zero (low h)]
      have : (R : ZMod (2^(h+3))) * high h 1 = 0 := by
        have : (R : ZMod (2^(h+3))) * high h 1 = ((2^(h+2) * (R * up 1) : ℤ) : ZMod (2^(h+3))) := by
          unfold high; push_cast; ring
        rw [this,Model.high_int,Int.cast_mul,h0,zero_mul]; simp [high]
      rw [this,mul_zero]
    have e2 := congrArg Model.a (F.injective e1)
    have e3 : high h 1 = high h 0 := by
      change high h 1 = 0 at e2
      rw [e2]; simp [high]
    exact absurd (high_injective e3) (by decide)
  have phi_inj : Function.Injective phi := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    have e1 : F ⟨0,k,0⟩ = F ⟨high h (psi k),0,0⟩ := by
      rw [hflat,hflat,Model.low_high,map_zero (low h),hk,Model.odd_high hRodd]
      simp [high]
    have e2 := congrArg Model.k (F.injective e1)
    exact e2
  let f : V → K := fun v => (F ⟨0,0,v⟩).k
  have hs' : ∀ v, ∃ n : ℤ, (n : ZMod (2^(h+3))) = (F ⟨0,0,v⟩).a := fun v => ZMod.intCast_surjective _
  choose s hs using hs'
  have hlift : ∀ v, F ⟨0,0,v⟩ = ⟨(s v : ZMod (2^(h+3))),f v,g v⟩ := fun v =>
    Model.ext (hs v).symm rfl rfl
  -- Wirkung auf der Frattinigruppe
  have hact : ∀ v a k,
      (D'.eps (g v) : ZMod (2^(h+3))) * ((R : ZMod (2^(h+3))) * a + high h (psi k))
        + high h (D'.tau (g v) * low h a + D'.act (g v) (bend (low h a) + phi k)) =
      (R : ZMod (2^(h+3))) * ((D.eps v : ZMod (2^(h+3))) * a
        + high h (D.tau v * low h a + D.act v k)) + high h (psi k) := by
    intro v a k
    have h1 := congrArg F (act_right hD v a k)
    rw [map_mul,split (_ + _) k v,map_mul,hflat,hflat,hlift,flat_mul hD'] at h1
    have h2 := congrArg Model.a h1
    rw [Model.mul_a] at h2
    simp only [Model.tail,Datum.carry,map_zero,mul_zero,hD'.right,up_zero,Int.cast_zero,add_zero,
      zero_mul,sub_zero,map_add,_root_.map_mul,low_cast,Model.low_high,hRodd,one_mul] at h2 ⊢
    linear_combination h2
  have hsign : ∀ v, D'.sign (g v) = D.sign v := by
    intro v
    have h1 := hact v 1 0
    rw [hone,map_zero psi,mul_one,mul_one] at h1
    simp only [show high h 0 = 0 by simp [high],add_zero,mul_add,Model.odd_high hRodd] at h1
    -- Vergleich modulo vier
    have h2 : (D'.eps (g v) * R - R * D.eps v : ZMod (2^(h+3))) =
        high h (D.tau v * 1 + D.act v 0 + (D'.tau (g v) + D'.act (g v) (bend 1 + phi 0))) := by
      rw [Model.high_add]
      have := Model.high_twice (h := h) (D'.tau (g v) + D'.act (g v) (bend 1 + phi 0))
      linear_combination h1 - this
    have h3 : (((D'.eps (g v) * R - R * D.eps v) - 2^(h+2) *
        up (D.tau v * 1 + D.act v 0 + (D'.tau (g v) + D'.act (g v) (bend 1 + phi 0))) : ℤ)
          : ZMod (2^(h+3))) = 0 := by
      rw [Int.cast_sub,sub_eq_zero]
      push_cast
      rw [h2]; unfold high; push_cast; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
    push_cast at h3
    have h4 : (4:ℤ) ∣ (D'.eps (g v) * R - R * D.eps v) := by
      have a1 : (4:ℤ) ∣ 2^(h+3) := ⟨2^(h+1),by ring⟩
      have a2 : (4:ℤ) ∣ 2^(h+2) := ⟨2^h,by ring⟩
      have := dvd_add (a1.trans h3) (a2.mul_right
        (up (D.tau v * 1 + D.act v 0 + (D'.tau (g v) + D'.act (g v) (bend 1 + phi 0)))))
      convert this using 1; ring
    have h5 : ¬ (2:ℤ) ∣ R := by
      rintro ⟨c,hc⟩
      rw [hc,Int.cast_mul,show ((2:ℤ) : F2) = 0 by decide,zero_mul] at hRodd
      exact absurd hRodd (by decide)
    simp only [Datum.eps] at h4
    have dich : ∀ a : F2, a = 0 ∨ a = 1 := by decide
    rcases dich (D'.sign (g v)) with e | e <;> rcases dich (D.sign v) with e' | e' <;>
      rw [e,e'] at h4 ⊢ <;> simp only [up_zero,show up 1 = 1 by decide] at h4 <;> omega
  have hepsM : ∀ v, D'.eps (g v) = D.eps v := fun v => Model.eps_eq (hsign v)
  have hlow : ∀ v x k, D'.tau (g v) * x + D'.act (g v) (bend x + phi k) = D.tau v * x + D.act v k := by
    intro v x k
    have h1 := hact v (up x : ℤ) k
    rw [low_cast,up_cast,hepsM] at h1
    apply high_injective (h := h)
    have h2 := Model.eps_high (D := D) (h := h) v (psi k)
    have h3 := Model.odd_high (h := h) hRodd (D.tau v * x + D.act v k)
    linear_combination h1 - h2 + h3
  -- Produkte der Lifts
  have hprod : ∀ u v,
      (s u : ZMod (2^(h+3))) + (D.eps u : ZMod (2^(h+3))) * s v
        + (D'.carry (g u) (g v) : ZMod (2^(h+3)))
        + ((2^(h+1) * up (D'.mid (g u) (g v)) : ℤ) : ZMod (2^(h+3)))
        + high h (D'.tau (g u) * (s v : F2) + D'.act (g u) (f v) + D'.top (g u) (g v)) =
      (R : ZMod (2^(h+3))) * ((D.carry u v : ZMod (2^(h+3)))
        + ((2^(h+1) * up (D.mid u v) : ℤ) : ZMod (2^(h+3))) + high h (D.top u v))
        + high h (psi (D.form u v)) + s (u+v) ∧
      f u + f v + D'.form (g u) (g v) =
        bend ((D.root u + D.sign u) * D.root v) + phi (D.form u v) + f (u+v) := by
    intro u v
    have h1 := congrArg F (lifts_mul (D := D) (h := h) u v)
    rw [map_mul,split _ _ (u+v),map_mul,hflat,hlift,hlift,hlift,flat_mul hD'] at h1
    constructor
    · have h2 := congrArg Model.a h1
      rw [Model.mul_a] at h2
      simp only [Model.tail,low_cast,hepsM] at h2
      exact h2
    · have h2 := congrArg Model.k h1
      rw [Model.mul_k] at h2
      have h3 : low h ((D.carry u v : ZMod (2^(h+3)))
          + ((2^(h+1) * up (D.mid u v) : ℤ) : ZMod (2^(h+3))) + high h (D.top u v)) =
          (D.root u + D.sign u) * D.root v := by
        rw [map_add,map_add,Model.low_high,low_cast,low_cast,D.carry_cast,Int.cast_mul,Int.cast_pow,
          show ((2:ℤ) : F2) = 0 by decide,zero_pow (by omega),zero_mul,add_zero,add_zero]
      rw [h3] at h2
      exact h2
  -- Die Wurzelform
  have hroot : ∀ v, D.sign v = 0 → D'.root (g v) = D.root v := by
    intro v hv
    have h1 : ∀ u v, (s u : F2) + (s v : F2) + (D'.root (g u) + D'.sign (g u)) * D'.root (g v) =
        (D.root u + D.sign u) * D.root v + (s (u+v) : F2) := by
      intro u v
      have h2 := congrArg (low h) (hprod u v).1
      have he : ((D.eps u : ℤ) : F2) = 1 := by
        unfold Datum.eps; generalize D.sign u = c; revert c; decide
      have hz : ∀ x : F2, ((2^(h+1) * up x : ℤ) : F2) = 0 := by
        intro x
        rw [Int.cast_mul,Int.cast_pow,show ((2:ℤ) : F2) = 0 by decide,zero_pow (by omega),zero_mul]
      simp only [map_add,_root_.map_mul,low_cast,Model.low_high,hz,he,hRodd,one_mul,add_zero,
        Datum.carry_cast] at h2
      exact h2
    have h2 := h1 v v
    have h3 := h1 0 0
    rw [hV,hsign,hv] at h2
    simp only [map_zero,add_zero,mul_zero] at h3
    revert h2 h3
    generalize (s v : F2) = a; generalize (s 0 : F2) = b
    generalize D'.root (g v) = c; generalize D.root v = d
    revert a b c d; decide
  obtain ⟨S,hS⟩ := exists_exact D D' g R hRodd hsign hroot
  have hcross : ∀ u v, (2^(h+1) : ℤ) ∣ (s u - S u) + (1 - 2 * up (D.sign u)) * (s v - S v)
      - (s (u+v) - S (u+v)) := by
    intro u v
    have h1 := (hprod u v).1
    have h2 := hS u v
    let X := D'.tau (g u) * (s v : F2) + D'.act (g u) (f v) + D'.top (g u) (g v)
    have h3 : (((s u + D.eps u * s v + D'.carry (g u) (g v) + 2^(h+1) * up (D'.mid (g u) (g v))
        + 2^(h+2) * up X) - (R * (D.carry u v + 2^(h+1) * up (D.mid u v) + 2^(h+2) * up (D.top u v))
        + 2^(h+2) * up (psi (D.form u v)) + s (u+v)) : ℤ) : ZMod (2^(h+3))) = 0 := by
      rw [Int.cast_sub,sub_eq_zero]
      unfold high at h1
      push_cast at h1 ⊢
      exact h1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
    push_cast at h3
    have h4 : (2^(h+1) : ℤ) ∣ 2^(h+3) := ⟨4,by ring⟩
    have h5 := h4.trans h3
    have h6 : (2^(h+1) : ℤ) ∣ 2^(h+1) * (up (D'.mid (g u) (g v)) + 2 * up X
        - R * up (D.mid u v) - 2 * R * up (D.top u v) - 2 * up (psi (D.form u v))) := dvd_mul_right _ _
    convert dvd_sub h5 h6 using 1
    unfold Datum.eps at h2 ⊢
    linear_combination -h2
  obtain ⟨j,m,hm⟩ := crossed D.sign hV h (fun v => s v - S v) hcross
  choose w hw using hm
  let S' : V → ℤ := fun v => S v + j * up (D.sign v)
  have hS' : ∀ u v, S' u + D.eps u * S' v + D'.carry (g u) (g v) = R * D.carry u v + S' (u+v) := by
    intro u v
    have h1 := hS u v
    simp only [S',map_add,up_add,up_mul,Datum.eps] at h1 ⊢
    linear_combination h1
  have hsS : ∀ v, s v = S' v + 2^h * up (m v) + 2^(h+1) * w v := by
    intro v; have := hw v; simp only [S']; linear_combination this
  have hpar : ∀ v, (s v : F2) = (S' v : F2) + tw h * m v := by
    intro v
    rw [hsS,Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,
      show ((2:ℤ) : F2) = 0 by decide,zero_pow (n := h+1) (by omega),zero_mul,add_zero,up_cast,tw]
    split
    · next h0 => rw [h0,pow_zero]
    · next h0 => rw [zero_pow h0]
  refine ⟨{
    g := g
    g_injective := g_inj
    phi := phi
    phi_injective := phi_inj
    psi := psi
    bend := bend
    power := R
    power_odd := hRodd
    whole := S'
    half := m
    quarter := w
    shift := f
    sign := hsign
    act := fun v k => by have := hlow v 0 k; simpa using this
    tau := fun v x => by have := hlow v x 0; simpa using this
    form := fun u v => (hprod u v).2
    exact := hS'
    close := fun u v => ?_ },fun x => ?_⟩
  · apply (Model.scale_zero (h := h) _).mp
    have h1 := (hprod u v).1
    rw [hpar] at h1
    have h2 := hS' u v
    have h3 := Model.half_boundary (D := D) m u v
    have h4 : 2^(h+1) * (up (m u) * up (m v) - up (D.sign u) * up (m v)
        + w u + D.eps u * w v - w (u+v) + up (D'.mid (g u) (g v)) - R * up (D.mid u v)) =
        s u + D.eps u * s v + D'.carry (g u) (g v) + 2^(h+1) * up (D'.mid (g u) (g v))
          - R * (D.carry u v + 2^(h+1) * up (D.mid u v)) - s (u+v) := by
      rw [hsS,hsS,hsS]
      linear_combination -h2 - 2^h * h3
    have h5 := congrArg (fun n : ℤ => (n : ZMod (2^(h+3)))) h4
    have h6 : ∀ (Y : ℤ) (X : F2), ((2^(h+1) * (Y + 2 * up X) : ℤ) : ZMod (2^(h+3))) =
        ((2^(h+1) * Y : ℤ) : ZMod (2^(h+3))) + high h X := by
      intro Y X; unfold high; push_cast; ring
    rw [h6]
    have h7 := Model.odd_high (h := h) hRodd (D.top u v)
    have h8 := Model.high_twice (h := h) (D.top u v)
    have h9 := Model.high_twice (h := h) (psi (D.form u v))
    rw [Model.high_add _ (psi _),Model.high_add _ (D.top u v)]
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul] at h1 h5 ⊢
    linear_combination h5 + h1 + h7 + h8 + h9
  · have h1 := split x.a x.k x.v
    change (F ⟨x.a,x.k,x.v⟩).v = g x.v
    rw [h1,map_mul,flat x.a x.k,flat_mul hD']
    rfl

end Extract

/-- Isomorphie der Modelle mit Erhalt der Frattinigruppe ist genau die Existenz eines
Links. Die rechte Seite hängt von h nur über `tw h` ab, also nicht für h ≥ 1. -/
theorem iso_iff_link [Finite V] [Finite K] {D D' : Datum V K} (hD : D.Closed) (hD' : D'.Closed)
    (hV : ∀ v : V, v+v=0) (hK : ∀ k : K, k+k=0) (h : ℕ) :
    (∃ F : Model D h ≃* Model D' h, ∀ x, (F x).v = 0 ↔ x.v = 0) ↔ Nonempty (Link (tw h) D D') := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨L,_⟩ := Extract.exists_link hD hD' hV hK F hF
    exact ⟨L⟩
  · rintro ⟨L⟩
    exact ⟨L.equiv h rfl,fun x => by
      rw [L.equiv_v]; exact map_eq_zero_iff L.g L.g_injective⟩

end Gruppen2048.Chain
