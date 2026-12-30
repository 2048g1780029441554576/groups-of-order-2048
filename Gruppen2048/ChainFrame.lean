module

public import Gruppen2048.ChainCocycle
public import Gruppen2048.ChainExtract

/-! # Gruppen mit einem Rahmen sind Modelle

Ein Rahmen besteht aus der Projektion auf Vec d und einer Parametrisierung des
Kerns durch ℤ/2^(h+3) × Vec k, auf dem die Gruppe wie im Modell wirkt.
`exists_model` liefert daraus Daten D mit `D.Closed` und einen Isomorphismus.
-/

@[expose] public section

namespace Gruppen2048.Chain

open Gruppen2048.Binary (Vec)
open Model (low high)

variable {d k h : ℕ}

/-- Die Wirkung mit Vorzeichen c und Verschiebung x auf dem zyklischen Teil. -/
def turn (h : ℕ) (c x : F2) (a : ZMod (2^(h+3))) : ZMod (2^(h+3)) :=
  ((1 - 2 * up c : ℤ) : ZMod (2^(h+3))) * a + high h (x * low h a)

structure Frame (G : Type) [Group G] (d k h : ℕ) where
  proj : G →* Multiplicative (Vec d)
  onto : Function.Surjective proj
  inc : Multiplicative (ZMod (2^(h+3)) × Vec k) →* G
  inj : Function.Injective inc
  exact : ∀ g, proj g = 1 ↔ ∃ x, inc x = g
  turns : ∀ g, ∃ c x : F2, ∀ a, g * inc (Multiplicative.ofAdd (a,0)) * g⁻¹ =
    inc (Multiplicative.ofAdd (turn h c x a,0))
  moves : ∀ g w, ∃ x : F2, g * inc (Multiplicative.ofAdd (0,w)) * g⁻¹ =
    inc (Multiplicative.ofAdd (high h x,w))

theorem turn_injective {c x c' x' : F2} (e : turn h c x 1 = turn h c' x' 1) : c = c' ∧ x = x' := by
  have hone : low h 1 = 1 := map_one _
  simp only [turn,hone,mul_one,high] at e
  rw [← Int.cast_add,← Int.cast_add,← sub_eq_zero,← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  push_cast at e
  have h8 : (4:ℤ) ∣ 2^(h+3) := ⟨2^(h+1),by ring⟩
  have h4 : (4:ℤ) ∣ 2^(h+2) := ⟨2^h,by ring⟩
  have hc : c = c' := by
    have h1 := h8.trans e
    have h2 := h4.mul_right (up x - up x')
    have h3 := dvd_sub h1 h2
    have h5 : (4:ℤ) ∣ 2 * up c' - 2 * up c := by convert h3 using 1; ring
    clear e h1 h2 h3
    revert h5; revert c c'; decide
  subst hc
  refine ⟨rfl,?_⟩
  have h1 : (2^(h+2) * 2 : ℤ) ∣ 2^(h+2) * (up x - up x') := by
    convert e using 1 <;> ring
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero _ (by decide))).mp h1
  clear e h1
  revert h2; revert x x'; decide

theorem turn_turn (c x c' x' : F2) (a : ZMod (2^(h+3))) :
    turn h c x (turn h c' x' a) = turn h (c+c') (x+x') a := by
  have hs : ∀ c : F2, ((1 - 2 * up c : ℤ) : F2) = 1 := by decide
  have hl : low h (turn h c' x' a) = low h a := by
    unfold turn
    rw [map_add,map_mul,map_intCast,Model.low_high,hs,one_mul,add_zero]
  have he : ∀ y, ((1 - 2 * up c : ℤ) : ZMod (2^(h+3))) * high h y = high h y :=
    fun y => Model.odd_high (hs c) y
  have hm : ((1 - 2 * up (c+c') : ℤ) : ZMod (2^(h+3))) =
      ((1 - 2 * up c : ℤ) : ZMod (2^(h+3))) * ((1 - 2 * up c' : ℤ) : ZMod (2^(h+3))) := by
    rw [← Int.cast_mul]; congr 1; clear hl he; revert c c'; decide
  conv_lhs => rw [turn,hl]
  have h1 := he (x' * low h a)
  unfold turn
  rw [hm,add_mul,Model.high_add]
  linear_combination h1

/-- Assoziativität des Modells erzwingt die Kozykelbedingung. -/
theorem closed_of_assoc {D : Datum (Vec d) (Vec k)}
    (h1 : ∀ v, D.top 0 v = 0) (h2 : ∀ v, D.top v 0 = 0)
    (ha : ∀ x y z : Model D h, x*y*z = x*(y*z)) : D.Closed := by
  refine ⟨h1,h2,fun u v w => ?_⟩
  have e := congrArg Model.a (ha ⟨0,0,u⟩ ⟨0,0,v⟩ ⟨0,0,w⟩)
  have hc := congrArg (fun n : ℤ => (n : ZMod (2^(h+3)))) (D.carry_assoc u v w)
  have hm := congrArg (fun n : ℤ => ((2^(h+1) * n : ℤ) : ZMod (2^(h+3)))) (D.mid_boundary u v w)
  have hz : ((2^(h+1) * (2 * (up (D.sign u) * up (D.mid v w)
        - up (D.mid u w) * up (D.mid v w) + up (D.mid u v) * up (D.mid u w))) : ℤ) : ZMod (2^(h+3))) =
      high h (D.sign u * D.mid v w + D.mid u w * D.mid v w + D.mid u v * D.mid u w) := by
    rw [← mul_assoc,← pow_succ,Model.high_int]
    congr 1
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,up_cast]
    rw [CharTwo.sub_eq_add]
  have he := Model.eps_high (D := D) (h := h) u (D.top v w)
  rw [Model.mul_a,Model.mul_a,Model.mul_a _ (_*_),Model.mul_a] at e
  simp only [Model.tail,Model.mul_v,Model.mul_k,Model.low_mul,map_zero,mul_zero,zero_add,add_zero] at e
  apply Extract.high_injective (h := h)
  simp only [Model.high_add] at e hz he ⊢
  push_cast at hc hm hz e
  have t1 := Model.high_twice (h := h) (D.top v w)
  have t2 := Model.high_twice (h := h) (D.top u (v+w))
  have t3 := Model.high_twice (h := h) (D.sign u * D.mid v w)
  have t4 := Model.high_twice (h := h) (D.mid u w * D.mid v w)
  have t5 := Model.high_twice (h := h) (D.mid u v * D.mid u w)
  linear_combination e - hc - hm - hz + he + t1 + t2 - t3 - t4 - t5

theorem turn_low (c x : F2) (a : ZMod (2^(h+3))) : low h (turn h c x a) = low h a := by
  have hs : ∀ c : F2, ((1 - 2 * up c : ℤ) : F2) = 1 := by decide
  unfold turn
  rw [map_add,map_mul,map_intCast,Model.low_high,hs,one_mul,add_zero]

theorem turn_add (c x : F2) (a b : ZMod (2^(h+3))) : turn h c x (a+b) = turn h c x a + turn h c x b := by
  unfold turn
  rw [map_add,mul_add,mul_add,Model.high_add]; ring

namespace Frame

variable {G : Type} [Group G] (R : Frame G d k h)

/-- Das Kernelement zu Exponent a und Klasse w. -/
def at' (a : ZMod (2^(h+3))) (w : Vec k) : G := R.inc (Multiplicative.ofAdd (a,w))

theorem at_mul (a b : ZMod (2^(h+3))) (w y : Vec k) : R.at' a w * R.at' b y = R.at' (a+b) (w+y) :=
  (map_mul R.inc _ _).symm

theorem at_zero : R.at' 0 0 = 1 := map_one R.inc

theorem at_inj {a b : ZMod (2^(h+3))} {w y : Vec k} (e : R.at' a w = R.at' b y) : a = b ∧ w = y := by
  have := congrArg Multiplicative.toAdd (R.inj e)
  exact Prod.mk.inj this

theorem proj_at (a : ZMod (2^(h+3))) (w : Vec k) : R.proj (R.at' a w) = 1 := (R.exact _).mpr ⟨_,rfl⟩

theorem exists_model : ∃ D : Datum (Vec d) (Vec k), D.Closed ∧
    ∃ F : Model D h ≃* G, ∀ x, R.proj (F x) = Multiplicative.ofAdd x.v := by
  have twk : ∀ a : Vec k, a + a = 0 := vec_twice
  -- Schnitt
  have hsec : ∀ v : Vec d, ∃ g, R.proj g = Multiplicative.ofAdd v ∧ (v = 0 → g = 1) := by
    intro v
    by_cases hv : v = 0
    · subst hv; exact ⟨1,map_one _,fun _ => rfl⟩
    · obtain ⟨g,hg⟩ := R.onto (Multiplicative.ofAdd v)
      exact ⟨g,hg,fun h => absurd h hv⟩
  choose e he he0' using hsec
  have he0 : e 0 = 1 := he0' 0 rfl
  -- Faktoren
  have hfac : ∀ u v, ∃ p : ZMod (2^(h+3)) × Vec k, e u * e v = R.at' p.1 p.2 * e (u+v) := by
    intro u v
    obtain ⟨x,hx⟩ := (R.exact (e u * e v * (e (u+v))⁻¹)).mp (by
      rw [map_mul,map_mul,map_inv,he,he,he,← ofAdd_add,mul_inv_cancel])
    exact ⟨x.toAdd,by
      change _ = R.inc x * _
      rw [hx,inv_mul_cancel_right]⟩
  choose p hp using hfac
  let n := fun u v => (p u v).1
  let f := fun u v => (p u v).2
  have hp : ∀ u v, e u * e v = R.at' (n u v) (f u v) * e (u+v) := hp
  -- Wirkung
  choose c x hturn using fun v => R.turns (e v)
  choose m hmove using fun v => R.moves (e v)
  have hact : ∀ v a w, e v * R.at' a w * (e v)⁻¹ = R.at' (turn h (c v) (x v) a + high h (m v w)) w := by
    intro v a w
    have h1 : R.at' a w = R.at' a 0 * R.at' 0 w := by rw [at_mul,add_zero,zero_add]
    have h2 : e v * R.at' a w * (e v)⁻¹ =
        (e v * R.at' a 0 * (e v)⁻¹) * (e v * R.at' 0 w * (e v)⁻¹) := by rw [h1]; group
    rw [h2]
    change e v * R.inc _ * (e v)⁻¹ * (e v * R.inc _ * (e v)⁻¹) = _
    rw [hturn,hmove]
    change R.at' _ 0 * R.at' _ w = _
    rw [at_mul,zero_add]
  have hkern : ∀ a w b y, R.at' a w * R.at' b y * (R.at' a w)⁻¹ = R.at' b y := by
    intro a w b y
    rw [at_mul,add_comm a b,add_comm w y,← at_mul,mul_inv_cancel_right]
  have hconj : ∀ u v a w, turn h (c u) (x u) (turn h (c v) (x v) a + high h (m v w)) + high h (m u w) =
      turn h (c (u+v)) (x (u+v)) a + high h (m (u+v) w) := by
    intro u v a w
    have h1 : e u * (e v * R.at' a w * (e v)⁻¹) * (e u)⁻¹ =
        R.at' (n u v) (f u v) * (e (u+v) * R.at' a w * (e (u+v))⁻¹) * (R.at' (n u v) (f u v))⁻¹ := by
      calc _ = (e u * e v) * R.at' a w * (e u * e v)⁻¹ := by group
        _ = _ := by rw [hp]; group
    rw [hact,hact,hact,hkern] at h1
    exact (R.at_inj h1).1
  have turn_zero : ∀ a b, turn h a b 0 = 0 := by intro a b; simp [turn,high]
  have turn_high : ∀ a b y, turn h a b (high h y) = high h y := by
    intro a b y
    have hs : ∀ c : F2, ((1 - 2 * up c : ℤ) : F2) = 1 := by decide
    unfold turn
    rw [Model.low_high,mul_zero,Model.odd_high (hs a)]; simp [high]
  have hm0 : ∀ v, m v 0 = 0 := by
    intro v
    have h1 := hact v 0 0
    rw [R.at_zero,mul_one,mul_inv_cancel,← R.at_zero,turn_zero,zero_add] at h1
    apply Extract.high_injective (h := h)
    rw [← (R.at_inj h1).1]; simp [high]
  have hcx : ∀ u v, c (u+v) = c u + c v ∧ x (u+v) = x u + x v := by
    intro u v
    have h1 := hconj u v 1 0
    rw [hm0,hm0,hm0,show high h 0 = 0 by simp [high],add_zero,add_zero,add_zero,turn_turn] at h1
    have h2 := turn_injective h1
    exact ⟨h2.1.symm,h2.2.symm⟩
  have hmv : ∀ u v w, m (u+v) w = m u w + m v w := by
    intro u v w
    have h1 := hconj u v 0 w
    rw [turn_zero,turn_zero,zero_add,zero_add,turn_high,← Model.high_add] at h1
    rw [← Extract.high_injective h1,add_comm]
  have hmw : ∀ v w y, m v (w+y) = m v w + m v y := by
    intro v w y
    have h1 : e v * R.at' 0 (w+y) * (e v)⁻¹ =
        (e v * R.at' 0 w * (e v)⁻¹) * (e v * R.at' 0 y * (e v)⁻¹) := by
      rw [← add_zero (0 : ZMod (2^(h+3))),← at_mul]; simp only [add_zero]; group
    rw [hact,hact,hact,at_mul,turn_zero,zero_add,zero_add,zero_add,← Model.high_add] at h1
    exact Extract.high_injective (R.at_inj h1).1
  let C : Vec d →+ F2 := AddMonoidHom.mk' c (fun u v => (hcx u v).1)
  let X : Vec d →+ F2 := AddMonoidHom.mk' x (fun u v => (hcx u v).2)
  let M : Vec d →+ Vec k →+ F2 := AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (m v) (hmw v)) (by
    intro u v; refine AddMonoidHom.ext fun w => ?_
    exact hmv u v w)
  -- Kozykelgleichungen
  have hco : ∀ u v w, n u v + n (u+v) w =
      turn h (c u) (x u) (n v w) + high h (m u (f v w)) + n u (v+w) ∧
      f u v + f (u+v) w = f v w + f u (v+w) := by
    intro u v w
    have h1 : e u * e v * e w = e u * (e v * e w) := mul_assoc _ _ _
    have h2 : e u * e v * e w = R.at' (n u v + n (u+v) w) (f u v + f (u+v) w) * e (u+v+w) := by
      rw [hp u v,mul_assoc,hp (u+v) w,← mul_assoc,at_mul]
    have h3 : e u * (e v * e w) =
        R.at' (turn h (c u) (x u) (n v w) + high h (m u (f v w)) + n u (v+w)) (f v w + f u (v+w))
          * e (u+v+w) := by
      rw [hp v w,← at_mul,← hact,add_assoc u v w,mul_assoc _ (R.at' _ (f u (v+w))),← hp u (v+w)]
      group
    rw [h2,h3] at h1
    exact R.at_inj (mul_right_cancel h1)
  have hn : ∀ v, (n 0 v = 0 ∧ f 0 v = 0) ∧ (n v 0 = 0 ∧ f v 0 = 0) := by
    intro v
    have h1 := hp 0 v
    have h2 := hp v 0
    rw [he0,one_mul,zero_add] at h1
    rw [he0,mul_one,add_zero] at h2
    have h3 := (mul_eq_right.mp h1.symm).trans R.at_zero.symm
    have h4 := (mul_eq_right.mp h2.symm).trans R.at_zero.symm
    exact ⟨R.at_inj h3,R.at_inj h4⟩
  obtain ⟨F,l,l0,hF⟩ := bilinear_split f (fun v => (hn v).1.2) (fun v => (hn v).2.2)
    (fun u v w => (hco u v w).2)
  let b : Vec d → Vec d → ℤ := fun u v => ((n u v).val : ℤ)
  have hbn : ∀ u v, ((b u v : ℤ) : ZMod (2^(h+3))) = n u v := by
    intro u v
    change (((n u v).val : ℤ) : ZMod (2^(h+3))) = _
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have hb : Twisted C (2^(h+1+1)) b := by
    intro u v w
    have h1 := (hco u v w).1
    rw [turn,← hbn,← hbn,← hbn,← hbn,add_assoc (_ * _) (high h _) (high h _),← Model.high_add,high] at h1
    rw [← sub_eq_zero] at h1
    generalize up (x u * low h (b v w : ZMod (2^(h+3))) + m u (f v w)) = q at h1
    have h2 : ((b u v + b (u+v) w - sgn C u * b v w - b u (v+w) - 2^(h+2) * q : ℤ) : ZMod (2^(h+3))) = 0 := by
      rw [← h1]
      simp only [sgn]
      change _ = _
      push_cast
      change (b u v : ZMod (2^(h+3))) + b (u+v) w - (1 - 2 * (up (c u) : ZMod (2^(h+3)))) * b v w - b u (v+w)
        - 2^(h+2) * q = _
      ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    push_cast at h2
    have h3 : (2^(h+2) : ℤ) ∣ 2^(h+3) := ⟨2,by ring⟩
    have h4 := dvd_add (h3.trans h2) (Dvd.intro q rfl : (2^(h+2):ℤ) ∣ 2^(h+2)*q)
    convert h4 using 1; ring
  obtain ⟨L,s,B,r,s0,hN⟩ := normal C (h+1) b
    (fun v => by change ((n 0 v).val : ℤ) = 0; rw [(hn v).1.1]; simp)
    (fun v => by change ((n v 0).val : ℤ) = 0; rw [(hn v).2.1]; simp) hb
  let D : Datum (Vec d) (Vec k) := {
    sign := C
    root := L
    tau := X
    mid := B
    act := M
    form := F
    top := fun u v => (r u v : F2) + x u * (s v : F2) + m u (l v) }
  let E : Vec d → G := fun v => R.at' (-(s v : ℤ)) (l v) * e v
  have hE0 : E 0 = 1 := by
    change R.at' (-((s 0 : ℤ) : ZMod (2^(h+3)))) (l 0) * e 0 = 1
    rw [s0,l0,he0,mul_one,Int.cast_zero,neg_zero,at_zero]
  have hEp : ∀ v, R.proj (E v) = Multiplicative.ofAdd v := by
    intro v; change R.proj (_ * _) = _; rw [map_mul,proj_at,one_mul,he]
  have hEact : ∀ v a w, E v * R.at' a w =
      R.at' ((D.eps v : ZMod (2^(h+3))) * a + high h (D.tau v * low h a + D.act v w)) w * E v := by
    intro v a w
    have h1 : e v * R.at' a w = R.at' (turn h (c v) (x v) a + high h (m v w)) w * e v := by
      rw [← hact]; group
    change R.at' _ _ * e v * _ = _ * (R.at' _ _ * e v)
    rw [mul_assoc,h1,← mul_assoc,← mul_assoc,at_mul,at_mul,add_comm (l v)]
    congr 2
    rw [turn,Model.high_add]
    change _ = ((1 - 2 * up (c v) : ℤ) : ZMod (2^(h+3))) * a + (high h (x v * low h a) + high h (m v w)) + _
    ring
  have hEE : ∀ u v, E u * E v = R.at' ((D.carry u v : ZMod (2^(h+3)))
      + ((2^(h+1) * up (D.mid u v) : ℤ) : ZMod (2^(h+3))) + high h (D.top u v)) (D.form u v) * E (u+v) := by
    intro u v
    have h1 : E u * E v = R.at' (-(s u : ℤ)) (l u) *
        (R.at' (turn h (c u) (x u) (-(s v : ℤ)) + high h (m u (l v))) (l v)) * (e u * e v) := by
      change R.at' _ _ * e u * (R.at' _ _ * e v) = _
      rw [← hact]; group
    rw [h1,hp]
    change _ = _ * (R.at' _ _ * e (u+v))
    rw [← mul_assoc,← mul_assoc,at_mul,at_mul,at_mul]
    have hh := hN u v
    have hhc := congrArg (fun z : ℤ => (z : ZMod (2^(h+3)))) hh
    have hr : ((2^(h+1+1) * r u v : ℤ) : ZMod (2^(h+3))) = high h (r u v) := Model.high_int h _
    have hlow : low h (-((s v : ℤ) : ZMod (2^(h+3)))) = (s v : F2) := by
      rw [map_neg,Extract.low_cast,CharTwo.neg_eq]
    congr 2
    · rw [turn,hlow,← hbn]
      change _ = (dih C L u v : ZMod (2^(h+3))) + ((2^(h+1) * up (B u v) : ℤ) : ZMod (2^(h+3)))
        + high h ((r u v : F2) + x u * (s v : F2) + m u (l v)) + _
      have hh2 : ((b u v : ℤ) : ZMod (2^(h+3))) = (dih C L u v : ZMod (2^(h+3)))
          + ((s u : ZMod (2^(h+3))) + ((1 - 2 * up (c u) : ℤ) : ZMod (2^(h+3))) * (s v : ZMod (2^(h+3)))
            - (s (u+v) : ZMod (2^(h+3))))
          + ((2^(h+1) * up (B u v) : ℤ) : ZMod (2^(h+3))) + high h (r u v) := by
        rw [← hr,hh]
        simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,sgn]
        rfl
      rw [hh2,Model.high_add,Model.high_add]
      ring
    · change l u + l v + f u v = F u v + l (u+v)
      have h2 := hF u v
      calc _ = (f u v + l (u+v)) + l (u+v) + l u + l v := by
            rw [add_assoc (f u v),twk,add_zero]; abel
        _ = F u v + l (u+v) + (l u + l u) + (l v + l v) := by rw [h2]; abel
        _ = _ := by rw [twk,twk,add_zero,add_zero]
  have hEinj : ∀ a w v b y u, R.at' a w * E v = R.at' b y * E u → a = b ∧ w = y ∧ v = u := by
    intro a w v b y u h1
    have hpm : ∀ a w v, R.proj (R.at' a w * E v) = Multiplicative.ofAdd v := by
      intro a w v; rw [map_mul,proj_at,one_mul,hEp]
    have h2 := congrArg R.proj h1
    rw [hpm,hpm] at h2
    have h3 : v = u := Multiplicative.ofAdd.injective h2
    subst h3
    have h4 := R.at_inj (mul_right_cancel h1)
    exact ⟨h4.1,h4.2,rfl⟩
  let F' : Model D h → G := fun z => R.at' z.a z.k * E z.v
  have hmul : ∀ y z : Model D h, F' (y*z) = F' y * F' z := by
    intro y z
    have h1 : F' y * F' z = R.at' y.a y.k * (E y.v * R.at' z.a z.k) * E z.v := by
      change _ * _ * (_ * _) = _; group
    rw [h1,hEact,mul_assoc,mul_assoc (R.at' _ z.k),hEE,← mul_assoc,← mul_assoc,at_mul,at_mul]
    change R.at' (y*z).a (y*z).k * E (y*z).v = _
    rw [Model.mul_a]
    congr 2
    simp only [Model.tail,Model.high_add]; ring
  have hinj : Function.Injective F' := by
    intro y z h1
    obtain ⟨h2,h3,h4⟩ := hEinj _ _ _ _ _ _ h1
    exact Model.ext h2 h3 h4
  have hsurj : Function.Surjective F' := by
    intro g
    obtain ⟨y,hy⟩ := (R.exact (g * (E (R.proj g).toAdd)⁻¹)).mp (by
      rw [map_mul,map_inv,hEp]; exact mul_inv_cancel _)
    refine ⟨⟨y.toAdd.1,y.toAdd.2,(R.proj g).toAdd⟩,?_⟩
    change R.inc y * _ = g
    rw [hy,inv_mul_cancel_right]
  have hassoc : ∀ y z w : Model D h, y*z*w = y*(z*w) := by
    intro y z w; apply hinj; rw [hmul,hmul,hmul,hmul,mul_assoc]
  have hone : F' ⟨0,0,0⟩ = 1 := by
    change R.at' 0 0 * E 0 = 1
    rw [at_zero,hE0,one_mul]
  have hhz : high h 0 = 0 := by simp [high]
  have htop1 : ∀ v, D.top 0 v = 0 := by
    intro v
    have h1 : (⟨0,0,0⟩ : Model D h) * ⟨0,0,v⟩ = ⟨0,0,v⟩ := by
      apply hinj; rw [hmul,hone,one_mul]
    have h2 := congrArg Model.a h1
    rw [Model.mul_a] at h2
    apply Extract.high_injective (h := h)
    rw [hhz]
    simpa [Model.tail,Datum.carry] using h2
  have htop2 : ∀ v, D.top v 0 = 0 := by
    intro v
    have h1 : (⟨0,0,v⟩ : Model D h) * ⟨0,0,0⟩ = ⟨0,0,v⟩ := by
      apply hinj; rw [hmul,hone,mul_one]
    have h2 := congrArg Model.a h1
    rw [Model.mul_a] at h2
    apply Extract.high_injective (h := h)
    rw [hhz]
    simpa [Model.tail,Datum.carry] using h2
  refine ⟨D,closed_of_assoc htop1 htop2 hassoc,
    { Equiv.ofBijective F' ⟨hinj,hsurj⟩ with map_mul' := hmul },fun z => ?_⟩
  change R.proj (R.at' _ _ * E z.v) = _
  rw [map_mul,proj_at,one_mul,hEp]

end Frame

end Gruppen2048.Chain
