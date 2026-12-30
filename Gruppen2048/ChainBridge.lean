module

public import Gruppen2048.ChainTypes
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Brücke zwischen zwei und mehr Einsen

Bei genau zwei Einsen hinter e hat der Wechsel v ↦ v·t^m(v) in der letzten Schicht
den Zusatz τ·m. Die Verschiebung `top += τ ⊗ l`, wobei l die Diagonale von `mid`
auf ker C ∩ ker act linear fortsetzt, führt beide Isomorphierelationen ineinander
über (`link_bridge`). Also ist die Anzahl in Fall I für jede Schwanzlänge gleich.
-/

@[expose] public section

namespace Gruppen2048.Chain

open Gruppen2048.Binary (Vec)

variable {d k : ℕ}

theorem map_scalar {A : Type} [AddCommGroup A] [Module F2 A] (f : A →+ F2) (a : F2) (w : A) :
    f (a • w) = a * f w := by
  rcases dich a with h | h
  · rw [h,zero_smul,map_zero,zero_mul]
  · rw [h,one_smul,one_mul]

/-- Skalares Vielfaches einer Linearform mit festem Vektor. -/
def ray (f : Vec d →+ F2) (w : Vec k) : Vec d →+ Vec k :=
  AddMonoidHom.mk' (fun v => f v • w) (fun u v => by rw [map_add,add_smul])

namespace Datum

variable (D : Datum (Vec d) (Vec k))

/-- Symmetrisierung der Kozykelbedingung. -/
theorem Closed.sum {D : Datum (Vec d) (Vec k)} (hD : D.Closed) (x v : Vec d) :
    let R := fun u v w => D.sign u * D.mid v w + D.mid u w * D.mid v w + D.mid u v * D.mid u w
      + D.tau u * ((D.root v + D.sign v) * D.root w) + D.act u (D.form v w)
    R x v v + R v x v + R v v x = 0 := by
  intro R
  have h1 := hD.cocycle x v v
  have h2 := hD.cocycle v x v
  have h3 := hD.cocycle v v x
  rw [vec_twice,hD.right] at h1
  rw [vec_twice,hD.left] at h3
  rw [add_comm v x] at h2 h3
  change _ = R x v v at h1
  change _ = R v x v at h2
  change _ = R v v x at h3
  rw [← h1,← h2,← h3]
  have two : (2 : F2) = 0 := by decide
  linear_combination (D.top x v + D.top (x+v) v + D.top v v + D.top v x + D.top v (x+v)) * two

/-- Auf dieser Menge verschwinden Vorzeichen und Wirkung. -/
def Quiet (v : Vec d) : Prop := D.sign v = 0 ∧ ∀ w, D.act v w = 0

theorem quiet_add {D : Datum (Vec d) (Vec k)} (hD : D.Closed) {u v : Vec d} (hu : D.Quiet u) (hv : D.Quiet v) :
    D.mid (u+v) (u+v) = D.mid u u + D.mid v v := by
  have h1 := hD.sum u v
  have h2 := hD.sum v u
  have h3 := hD.sum u u
  have h4 := hD.sum v v
  simp only [hu.1,hv.1,hu.2,hv.2,zero_mul,zero_add,add_zero] at h1 h2 h3 h4
  simp only [map_add,AddMonoidHom.add_apply]
  revert h1 h2 h3 h4
  generalize D.mid u v = a; generalize D.mid v u = b; generalize D.mid u u = c
  generalize D.mid v v = e; generalize D.tau u = f; generalize D.tau v = g
  generalize D.root u = i; generalize D.root v = j
  revert a b c e f g i j; decide

/-- Die lineare Fortsetzung der Diagonale von `mid`. -/
def Extends (l : Vec d →+ F2) : Prop := ∀ v, D.Quiet v → l v = D.mid v v

theorem exists_extends {D : Datum (Vec d) (Vec k)} (hD : D.Closed) : ∃ l, D.Extends l := by
  let R : Submodule F2 (Vec d) := {
    carrier := {v | D.Quiet v}
    zero_mem' := ⟨map_zero _,fun w => by rw [map_zero]; rfl⟩
    add_mem' := fun {u v} hu hv => ⟨by rw [map_add,hu.1,hv.1,add_zero],fun w => by
      rw [map_add,AddMonoidHom.add_apply,hu.2,hv.2,add_zero]⟩
    smul_mem' := fun a v hv => by
      rcases dich a with h | h
      · rw [h,zero_smul]; exact ⟨map_zero _,fun w => by rw [map_zero]; rfl⟩
      · rw [h,one_smul]; exact hv }
  let f : R →+ F2 := AddMonoidHom.mk' (fun v => D.mid v.1 v.1) (fun u v => quiet_add hD u.2 v.2)
  obtain ⟨g,hg⟩ := (f.toZModLinearMap 2).exists_extend
  exact ⟨g.toAddMonoidHom,fun v hv => LinearMap.congr_fun hg ⟨v,hv⟩⟩

open Classical in
noncomputable def line : Vec d →+ F2 := if h : ∃ l, D.Extends l then h.choose else 0

theorem line_extends {D : Datum (Vec d) (Vec k)} (hD : D.Closed) : D.Extends D.line := by
  have h := exists_extends hD
  unfold line
  rw [dite_eq_left h]; exact h.choose_spec

/-- Die Verschiebung der obersten Schicht um τ ⊗ l. -/
noncomputable def turnTop : Datum (Vec d) (Vec k) :=
  D.retop (fun u v => D.top u v + D.tau u * D.line v)

theorem turnTop_closed {D : Datum (Vec d) (Vec k)} (hD : D.Closed) : D.turnTop.Closed := by
  refine ⟨fun v => ?_,fun v => ?_,fun u v w => ?_⟩
  · change D.top 0 v + D.tau 0 * D.line v = 0
    rw [hD.left,map_zero,zero_mul,add_zero]
  · change D.top v 0 + D.tau v * D.line 0 = 0
    rw [hD.right,map_zero,mul_zero,add_zero]
  · have h := hD.cocycle u v w
    change D.top u v + D.tau u * D.line v + (D.top (u+v) w + D.tau (u+v) * D.line w)
      + (D.top v w + D.tau v * D.line w) + (D.top u (v+w) + D.tau u * D.line (v+w)) = _
    refine Eq.trans ?_ h
    rw [map_add,map_add]
    have two : (2 : F2) = 0 := by decide
    linear_combination (D.tau u * D.line v + D.tau u * D.line w + D.tau v * D.line w) * two

theorem turnTop_twice : D.turnTop.turnTop = D := by
  have h : D.turnTop.turnTop = D.retop (fun u v => D.top u v + D.tau u * D.line v + D.tau u * D.line v) := rfl
  rw [h]
  have h2 : (fun u v => D.top u v + D.tau u * D.line v + D.tau u * D.line v) = D.top := by
    funext u v; rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [h2]; rfl

/-- Ein Element mit x² = t ungerade und positivem Vorzeichen. -/
theorem Proper.root {D : Datum (Vec d) (Vec k)} (hP : D.Proper) : ∃ x, D.sign x = 0 ∧ D.root x = 1 := by
  by_contra! hn
  have h1 : AddSubgroup.closure (Set.range D.diag) ≤ (AddMonoidHom.fst F2 (Vec k)).ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨v,rfl⟩
    change (D.root v + D.sign v) * D.root v = 0
    have := hn v
    revert this
    generalize D.sign v = a; generalize D.root v = b; revert a b; decide
  rw [hP] at h1
  have h2 : ((1,0) : F2 × Vec k) ∈ (AddMonoidHom.fst F2 (Vec k)).ker := h1 trivial
  exact absurd (show (1 : F2) = 0 from h2) (by decide)

/-- Eine Linearform, die auf den ruhigen Elementen verschwindet. -/
theorem quiet_dual (n : Vec d →+ F2) (hn : ∀ v, D.Quiet v → n v = 0) :
    ∃ (c : F2) (w : Vec k), ∀ v, n v = c * D.sign v + D.act v w := by
  let L : F2 × Vec k → Vec d →ₗ[F2] F2 := fun a =>
    (AddMonoidHom.mk' (fun v => a.1 * D.sign v + D.act v a.2) (by
      intro u v; simp only [map_add,AddMonoidHom.add_apply]; ring)).toZModLinearMap 2
  have h1 : n.toZModLinearMap 2 ∈ Submodule.span F2 (Set.range L) := by
    apply mem_span_of_iInf_ker_le_ker
    intro v hv
    rw [Submodule.mem_iInf] at hv
    have h0 : ∀ a : F2 × Vec k, a.1 * D.sign v + D.act v a.2 = 0 := fun a => hv a
    refine hn v ⟨?_,fun w => ?_⟩
    · have := h0 (1,0); rwa [map_zero,add_zero,one_mul] at this
    · have := h0 (0,w); rwa [zero_mul,zero_add] at this
  have h2 : ∀ m ∈ Submodule.span F2 (Set.range L), ∃ a, m = L a := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x hx => obtain ⟨a,rfl⟩ := hx; exact ⟨a,rfl⟩
    | zero => exact ⟨0,by
        refine LinearMap.ext fun v => ?_
        change 0 = (0 : F2) * D.sign v + D.act v 0
        rw [map_zero,zero_mul,add_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,rfl⟩ := hx; obtain ⟨b,rfl⟩ := hy
      refine ⟨a+b,LinearMap.ext fun v => ?_⟩
      change (a.1 * D.sign v + D.act v a.2) + (b.1 * D.sign v + D.act v b.2) =
        (a.1+b.1) * D.sign v + D.act v (a.2+b.2)
      rw [map_add]; ring
    | smul c x _ hx =>
      obtain ⟨a,rfl⟩ := hx
      refine ⟨c • a,LinearMap.ext fun v => ?_⟩
      change c * (a.1 * D.sign v + D.act v a.2) = (c * a.1) * D.sign v + D.act v (c • a.2)
      rw [map_scalar]; ring
  obtain ⟨a,ha⟩ := h2 _ h1
  exact ⟨a.1,a.2,fun v => LinearMap.congr_fun ha v⟩

end Datum

/-- Die Brücke: der Zusatz τ·m wird durch `turnTop` ausgeglichen. -/
theorem link_bridge {e : F2} {D D' : Datum (Vec d) (Vec k)} (hD : D.Closed) (hP : D.Proper)
    (hD' : D'.Closed) (L : Link e D D') : Nonempty (Link (e+1) D.turnTop D'.turnTop) := by
  have phi_surj : Function.Surjective L.phi := Finite.injective_iff_surjective.mp L.phi_injective
  let l := D.line
  let l' := D'.line
  let n : Vec d →+ F2 := L.half + l'.comp L.g + l
  have hn : ∀ v, D.Quiet v → n v = 0 := by
    intro v hv
    have hv' : D'.Quiet (L.g v) := ⟨by rw [L.sign,hv.1],fun w => by
      obtain ⟨y,rfl⟩ := phi_surj w
      rw [L.act,hv.2]⟩
    change L.half v + l' (L.g v) + l v = 0
    rw [Datum.line_extends hD v hv,Datum.line_extends hD' _ hv']
    have h1 := L.close v v
    have h0 := L.close 0 0
    rw [vec_twice] at h1
    have hq : (2:ℤ) ∣ L.quarter 0 := by
      simp only [map_zero,add_zero,up_zero,Datum.eps] at h0
      omega
    have h2 : (2:ℤ) ∣ up (L.half v) * up (L.half v) + up (D'.mid (L.g v) (L.g v))
        - L.power * up (D.mid v v) := by
      simp only [Datum.eps,hv.1,up_zero] at h1
      have h3 := (show (2:ℤ) ∣ 4 from ⟨2,rfl⟩).trans h1
      generalize up (D'.tau (L.g v) * _ + _ + _ + _ + _) = X at h3
      have h4 : (2:ℤ) ∣ 2 * L.quarter v - L.quarter 0 + 2 * X :=
        dvd_add (dvd_sub (Dvd.intro _ rfl) hq) (Dvd.intro _ rfl)
      have := dvd_sub h3 h4
      convert this using 1; ring
    have h3 := (cast_dvd _).mpr h2
    simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,up_cast,L.power_odd,one_mul] at h3
    revert h3
    generalize L.half v = a; generalize D'.mid (L.g v) (L.g v) = b; generalize D.mid v v = c
    revert a b c; decide
  obtain ⟨c0,w0,hw⟩ := D.quiet_dual n hn
  obtain ⟨x,hx,hx1⟩ := hP.root
  -- C·τ im Verschiebungsraum
  let m0 : Vec d →+ F2 := D.mid x + D.mid.flip x
  have hct : ∀ v, D.tau v * D.sign v = m0 v * m0 v + D.sign v * m0 v
      + D.tau x * ((D.root v + D.sign v) * D.root v) + D.act x (D.form v v)
      + D.act v (D.form x v + D.form v x) := by
    intro v
    have h1 := hD.sum x v
    simp only [hx,hx1] at h1
    change _ = (D.mid x v + D.mid v x) * (D.mid x v + D.mid v x) + D.sign v * (D.mid x v + D.mid v x) + _ + _ + _
    rw [map_add]
    revert h1
    generalize D.mid x v = a; generalize D.mid v x = b; generalize D.mid v v = c
    generalize D.sign v = s; generalize D.tau v = t; generalize D.tau x = t'
    generalize D.root v = r
    generalize D.act x (D.form v v) = i; generalize D.act v (D.form x v) = j
    generalize D.act v (D.form v x) = q
    have two : (2 : F2) = 0 := by decide
    have sqr : ∀ y : F2, y * y = y := by decide
    intro h1
    linear_combination h1 - (a*b + b * c + a*c + a*b + s*b) * two
      + (-t*r - s*a - s*t'*r + a*b - a*a - b*b - t'*r*r - i - j - q) * two
  let m : Vec d →+ F2 := AddMonoidHom.mk' (fun v => c0 * m0 v) (fun u v => by rw [map_add,mul_add])
  let pol : Vec d →+ Vec k := D.form x + D.form.flip x
  let f0 : Vec d →+ Vec k := AddMonoidHom.mk' (fun v => c0 • L.phi (pol v) + D.tau v • L.phi w0
      + (L.half v + l' (L.g v)) • L.bend 1) (fun u v => by
    simp only [map_add,add_smul,smul_add]; abel)
  let ps : Vec k →+ F2 := AddMonoidHom.mk' (fun w => c0 * D.act x w) (fun u v => by rw [map_add,mul_add])
  let c := c0 * D.tau x
  let B : Vec d → Vec d → F2 := fun u v =>
    D'.tau (L.g u) * L.half v + D'.tau (L.g u) * l' (L.g v) + D.tau u * l v
      + D'.act (L.g u) (f0 v) + ps (D.form u v) + c * ((D.root u + D.sign u) * D.root v)
      + m u * m v + D.sign u * m v
  have hBd : ∀ v, B v v = 0 := by
    intro v
    have h1 := L.tau v 1
    rw [mul_one,mul_one] at h1
    have h2 := hct v
    have h3 := hw v
    change L.half v + l' (L.g v) + l v = _ at h3
    have h4 : D'.act (L.g v) (f0 v) = c0 * D.act v (pol v) + D.tau v * D.act v w0
        + (L.half v + l' (L.g v)) * D'.act (L.g v) (L.bend 1) := by
      change D'.act (L.g v) (c0 • L.phi (pol v) + D.tau v • L.phi w0
        + (L.half v + l' (L.g v)) • L.bend 1) = _
      rw [map_add,map_add,map_scalar,map_scalar,map_scalar,L.act,L.act]
    change D'.tau (L.g v) * L.half v + D'.tau (L.g v) * l' (L.g v) + D.tau v * l v
      + D'.act (L.g v) (f0 v) + c0 * D.act x (D.form v v)
      + c0 * D.tau x * ((D.root v + D.sign v) * D.root v)
      + (c0 * m0 v) * (c0 * m0 v) + D.sign v * (c0 * m0 v) = 0
    rw [h4]
    change D.tau v * D.sign v = _ + D.act v (pol v) at h2
    have two : (2 : F2) = 0 := by decide
    have sqr : ∀ y : F2, y * y = y := by decide
    have h5 := sqr c0
    linear_combination (L.half v + l' (L.g v)) * h1 + D.tau v * h3 - c0 * h2
      + (m0 v * m0 v) * h5 + (c0 * D.tau v * D.sign v + D.tau v * D.act v w0) * two
  have hBl : ∀ u v w, B (u+v) w = B u w + B v w := by
    intro u v w; simp only [B,map_add,AddMonoidHom.add_apply]; ring
  have hBr : ∀ u v w, B u (v+w) = B u v + B u w := by
    intro u v w; simp only [B,map_add]; ring
  obtain ⟨r,r0,hr⟩ := Binary.Third.split_diagonal (fun u v => (fun _ => B u v : Vec 1))
    (fun v => by funext _; have := hBl 0 0 v; rw [add_zero] at this; exact left_eq_add.mp this)
    (fun v => by funext _; have := hBr v 0 0; rw [add_zero] at this; exact left_eq_add.mp this)
    (fun u v w => by
      funext _
      change B u v + B (u+v) w = B v w + B u (v+w)
      rw [hBl,hBr]; ring) (fun v => by funext _; exact hBd v)
  have hr' : ∀ u v, B u v = r u 0 + r v 0 + r (u+v) 0 := by
    intro u v
    have h1 : B u v + r (u+v) 0 = r u 0 + r v 0 := congrFun (hr u v) 0
    rw [← h1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  refine ⟨{
    g := L.g
    g_injective := L.g_injective
    phi := L.phi
    phi_injective := L.phi_injective
    psi := L.psi + ps
    bend := L.bend
    power := L.power
    power_odd := L.power_odd
    whole := L.whole
    half := L.half
    quarter := fun v => L.quarter v + up (m v) + up c * up (D.root v) + 2 * up (r v 0)
    shift := fun v => L.shift v + f0 v
    sign := L.sign
    act := L.act
    tau := L.tau
    form := fun u v => ?_
    exact := L.exact
    close := fun u v => ?_ }⟩
  · have h1 := L.form u v
    change L.shift u + f0 u + (L.shift v + f0 v) + D'.form (L.g u) (L.g v) =
      L.bend ((D.root u + D.sign u) * D.root v) + L.phi (D.form u v) + (L.shift (u+v) + f0 (u+v))
    rw [map_add f0,← add_assoc _ (L.shift (u+v)),← h1]; abel
  · have h1 := L.close u v
    let X := D'.tau (L.g u) * ((L.whole v : F2) + e * L.half v) + D'.act (L.g u) (L.shift v)
      + D'.top (L.g u) (L.g v) + D.top u v + L.psi (D.form u v)
    change (4:ℤ) ∣ up (L.half u) * up (L.half v) - up (D.sign u) * up (L.half v)
      + (L.quarter u + up (m u) + up c * up (D.root u) + 2 * up (r u 0))
      + D.eps u * (L.quarter v + up (m v) + up c * up (D.root v) + 2 * up (r v 0))
      - (L.quarter (u+v) + up (m (u+v)) + up c * up (D.root (u+v)) + 2 * up (r (u+v) 0))
      + up (D'.mid (L.g u) (L.g v)) - L.power * up (D.mid u v)
      + 2 * up (D'.tau (L.g u) * ((L.whole v : F2) + (e+1) * L.half v)
        + D'.act (L.g u) (L.shift v + f0 v) + (D'.top (L.g u) (L.g v) + D'.tau (L.g u) * l' (L.g v))
        + (D.top u v + D.tau u * l v) + (L.psi (D.form u v) + ps (D.form u v)))
    have hX : D'.tau (L.g u) * ((L.whole v : F2) + (e+1) * L.half v)
        + D'.act (L.g u) (L.shift v + f0 v) + (D'.top (L.g u) (L.g v) + D'.tau (L.g u) * l' (L.g v))
        + (D.top u v + D.tau u * l v) + (L.psi (D.form u v) + ps (D.form u v)) =
        X + (r u 0 + r v 0 + r (u+v) 0) + c * ((D.root u + D.sign u) * D.root v)
          + (m u * m v + D.sign u * m v) := by
      rw [← hr',map_add]
      simp only [X,B]
      have two : (2 : F2) = 0 := by decide
      linear_combination -(c * ((D.root u + D.sign u) * D.root v) + m u * m v + D.sign u * m v) * two
    rw [hX]
    -- modulo vier ist 2·up additiv
    have cg : ∀ (a : F2) (z : ℤ), ((z : ℤ) : F2) = a → (4:ℤ) ∣ 2 * up a - 2 * z := by
      intro a z hz
      have h3 := (cast_dvd (up a - z)).mp (by rw [Int.cast_sub,up_cast,hz,sub_self])
      obtain ⟨q,hq⟩ := h3
      exact ⟨q,by linear_combination 2 * hq⟩
    have hm := Model.half_boundary (D := D) m u v
    have hc := D.two_carry u v
    have hcc := D.carry_cast u v
    have hrr := cg (X + (r u 0 + r v 0 + r (u+v) 0) + c * ((D.root u + D.sign u) * D.root v)
          + (m u * m v + D.sign u * m v))
      (up X - (up (r u 0) + D.eps u * up (r v 0) - up (r (u+v) 0)) - up c * D.carry u v
        - (up (m u) * up (m v) - up (D.sign u) * up (m v))) (by
      have he : ((D.eps u : ℤ) : F2) = 1 := by
        unfold Datum.eps; generalize D.sign u = c; revert c; decide
      simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,up_cast,he,hcc,one_mul,CharTwo.sub_eq_add])
    change (4:ℤ) ∣ _ + 2 * up X at h1
    have h2 := dvd_add h1 hrr
    convert h2 using 1
    linear_combination hm - up c * hc

/-- Die Zahl der Klassen hängt nicht vom Schalter ab. -/
theorem switch_card (d k : ℕ) : Nat.card (FallTypes 1 d k) = Nat.card (FallTypes 0 d k) := by
  let t : Good d k → Good d k := fun D =>
    ⟨D.1.turnTop,Datum.turnTop_closed D.2.1,D.2.2⟩
  have ht : ∀ D, t (t D) = D := fun D => Subtype.ext D.1.turnTop_twice
  let T : Good d k ≃ Good d k := ⟨t,t,ht,ht⟩
  refine Nat.card_congr (Quotient.congr T fun D D' => ?_)
  change Nonempty (Link 1 D.1 D'.1) ↔ Nonempty (Link 0 (t D).1 (t D').1)
  constructor
  · rintro ⟨L⟩
    have := link_bridge D.2.1 D.2.2 D'.2.1 L
    rwa [show (1 + 1 : F2) = 0 by decide] at this
  · rintro ⟨L⟩
    have := link_bridge (t D).2.1 (t D).2.2 (t D').2.1 L
    rw [zero_add] at this
    change Nonempty (Link 1 (t (t D)).1 (t (t D')).1) at this
    rwa [ht,ht] at this

theorem switch_card' (e : F2) (d k : ℕ) : Nat.card (FallTypes e d k) = Nat.card (FallTypes 0 d k) := by
  rcases dich e with h | h
  · rw [h]
  · rw [h,switch_card]

/-- Vergleichssatz: Die Anzahl der Typen in Fall I mit Schichten d, k+1, 1^(h+2)
ist für alle h ≥ 0 gleich, also schon durch zwei Einsen bestimmt. -/
theorem fall_compare (d k h h' : ℕ) :
    Nat.card {t : Types (2^(d+k+h+3)) // IsFall d k h t} =
      Nat.card {t : Types (2^(d+k+h'+3)) // IsFall d k h' t} := by
  rw [fall_card,fall_card,switch_card' (tw h),switch_card' (tw h')]

/-- Ein Profil der Ordnung 2048 mit langem Einserschwanz zerfällt in Fall I,
der durch `FallTypes 0 d k` gezählt wird, und Fall II. -/
theorem profile_fall (d k h : ℕ) (hs : d+k+h+3 = 11) :
    profileCount (tailProfile d k h) = Nat.card (FallTypes 0 d k) +
      Nat.card {t : T // profile t = tailProfile d k h ∧ ¬ Squares t} := by
  classical
  have h1 : Nat.card {t : T // profile t = tailProfile d k h ∧ Squares t} = Nat.card (FallTypes 0 d k) := by
    rw [← switch_card' (tw h),← fall_card d k h,hs]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun t => (profile_isFall hs t).symm))
  rw [← h1,profileCount,← Nat.card_sum]
  refine Nat.card_congr ?_
  exact {
    toFun := fun t => if hq : Squares t.1 then Sum.inl ⟨t.1,t.2,hq⟩ else Sum.inr ⟨t.1,t.2,hq⟩
    invFun := Sum.elim (fun t => ⟨t.1,t.2.1⟩) (fun t => ⟨t.1,t.2.1⟩)
    left_inv := fun t => by by_cases hq : Squares t.1 <;> simp [hq]
    right_inv := fun t => by
      rcases t with ⟨t,hp,hq⟩ | ⟨t,hp,hq⟩ <;> simp [hq] }

end Gruppen2048.Chain
