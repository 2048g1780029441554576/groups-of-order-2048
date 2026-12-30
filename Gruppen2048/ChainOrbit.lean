module

public import Gruppen2048.ChainCarry

/-! # Fall I als Bahnenzahl einer linearen Wirkung -/

@[expose] public section

namespace Gruppen2048.Chain

open Gruppen2048.Binary (Vec F Pair diag bil columns pol)
open Gruppen2048.Binary.Third (Covec Coeffs First toField fromField changeCoeffs)

variable {d k : ℕ}

/-- Der lineare Teil eines Links als Gruppenelement. -/
theorem Link.element {D D' : Datum (Vec d) (Vec k)} {M M' : Mark d k} {c c' : Coeffs d} (L : Link 0 D D')
    (h : Carries D M c) (h' : Carries D' M' c') :
    ∃ g : First d × Turn k, g • M = M' ∧ ∀ v, g.1 v = L.g v := by
  have hw : L.whole 0 = 0 := L.whole_zero
  -- b' stimmt auf ker C mit b überein
  let e : Vec d →+ F2 := D'.root.comp L.g + D.root
  have he : ∀ v, D.sign v = 0 → e v = 0 := by
    intro v hv
    have h1 := L.exact v v
    have h2 := congrArg (fun n : ℤ => (n : F2)) h1
    simp only [Int.cast_add,Int.cast_mul,eps_cast,L.power_odd,Datum.carry_cast,L.sign,hv,vec_twice,hw,
      Int.cast_zero,add_zero,one_mul] at h2
    have sqr : ∀ y : F2, y * y = y := by decide
    rw [sqr,sqr] at h2
    change D'.root (L.g v) + D.root v = 0
    linear_combination h2 + (D.root v - (L.whole v : F2)) * two_eq
  obtain ⟨s,hs⟩ : ∃ s : F2, ∀ v, e v = s * D.sign v := by
    by_cases hy : ∃ y, D.sign y = 1
    · obtain ⟨y,hy⟩ := hy
      refine ⟨e y,fun v => ?_⟩
      rcases dich (D.sign v) with a | a
      · rw [he v a,a,mul_zero]
      · have h1 := he (v+y) (by rw [map_add,a,hy]; decide)
        rw [map_add] at h1
        rw [a,mul_one]; linear_combination h1 - e y * two_eq
    · refine ⟨0,fun v => ?_⟩
      have a : D.sign v = 0 := (dich _).resolve_right fun h => hy ⟨v,h⟩
      rw [he v a,a,mul_zero]
  have bg : Function.Bijective L.g := Finite.injective_iff_bijective.mp L.g_injective
  have bp : Function.Bijective L.phi := Finite.injective_iff_bijective.mp L.phi_injective
  let P : First d := LinearEquiv.ofBijective (L.g.toZModLinearMap 2) bg
  let A : First k := LinearEquiv.ofBijective (L.phi.toZModLinearMap 2) bp
  have hP : ∀ v, P v = L.g v := fun _ => rfl
  have hA : ∀ v, A v = L.phi v := fun _ => rfl
  have h0 : L.shift 0 = 0 := by
    have := L.form 0 0
    simp only [map_zero,AddMonoidHom.zero_apply,add_zero,mul_zero,zero_add] at this
    exact left_eq_add.mp this.symm
  have hq : ∀ v, D'.form (L.g v) (L.g v) = L.bend ((D.root v + D.sign v) * D.root v) + L.phi (D.form v v) := by
    intro v
    have := L.form v v
    rwa [vec_twice,vec_twice,h0,zero_add,add_zero] at this
  have hb : ∀ x : F2, L.bend x = x • L.bend 1 := by
    intro x
    rcases dich x with a | a
    · rw [a,map_zero,zero_smul]
    · rw [a,one_smul]
  refine ⟨(P,⟨A,L.bend 1,s⟩),Mark.ext (LinearMap.ext fun w => ?_) (LinearMap.ext fun w => ?_)
    (LinearMap.ext fun w => ?_) (LinearMap.ext fun w => LinearMap.ext fun y => ?_) (funext fun w => ?_),hP⟩
  · obtain ⟨v,rfl⟩ := P.surjective w
    rw [Mark.smul_C,LinearEquiv.symm_apply_apply,← h.sign,← L.sign,h'.sign]; rfl
  · obtain ⟨v,rfl⟩ := P.surjective w
    rw [Mark.smul_b]
    change M.b (P.symm (P v)) + s * M.C (P.symm (P v)) = _
    rw [LinearEquiv.symm_apply_apply,← h.sign,← h.root,← h'.root]
    have h1 : D'.root (L.g v) + D.root v = s * D.sign v := hs v
    change _ = D'.root (L.g v)
    linear_combination -h1 + D.root v * two_eq
  · obtain ⟨v,rfl⟩ := P.surjective w
    rw [Mark.smul_tau]
    change M.tau (P.symm (P v)) + M.mu (P.symm (P v)) (A.symm (L.bend 1)) = _
    rw [LinearEquiv.symm_apply_apply,← h.tau,← h.act,← h'.tau]
    have h1 := L.tau v 1
    have h2 := L.act v (A.symm (L.bend 1))
    rw [← hA,LinearEquiv.apply_symm_apply] at h2
    change _ = D'.tau (L.g v)
    rw [← h2]
    linear_combination -h1 + D'.act (L.g v) (L.bend 1) * two_eq
  · obtain ⟨v,rfl⟩ := P.surjective w
    obtain ⟨z,rfl⟩ := A.surjective y
    rw [Mark.smul_mu]
    change M.mu (P.symm (P v)) (A.symm (A z)) = _
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,← h.act,← h'.act]
    exact (L.act v z).symm
  · obtain ⟨v,rfl⟩ := P.surjective w
    rw [Mark.smul_q]
    change A (M.q (P.symm (P v))) + M.Q (P.symm (P v)) • L.bend 1 = _
    rw [LinearEquiv.symm_apply_apply,← h.form,← h'.form,← h.q_value,← hb]
    change L.phi (D.form v v) + _ = D'.form (L.g v) (L.g v)
    rw [hq,add_comm]

/-- Ein Gruppenelement als linearer Wechsel. -/
theorem element_match {D D' : Datum (Vec d) (Vec k)} {M : Mark d k} {c c' : Coeffs d} (g : First d × Turn k)
    (h : Carries D M c) (h' : Carries D' (g • M) c') : ∃ L : Match D D', ∀ v, L.g v = g.1 v := by
  refine ⟨{
    g := g.1.toAddEquiv
    phi := g.2.A.toAddEquiv
    bend := AddMonoidHom.mk' (fun x : F2 => x • g.2.x) (fun x y => add_smul x y _)
    flip := g.2.s
    sign := fun v => ?_
    root := fun v => ?_
    act := fun v w => ?_
    tau := fun v x => ?_
    form := fun v => ?_ },fun _ => rfl⟩
  · change D'.sign (g.1 v) = _
    rw [h'.sign,Mark.smul_C,LinearEquiv.symm_apply_apply,h.sign]
  · change D'.root (g.1 v) = _
    rw [h'.root,Mark.smul_b,LinearEquiv.symm_apply_apply,h.sign,h.root]
  · change D'.act (g.1 v) (g.2.A w) = _
    rw [h'.act,Mark.smul_mu,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,h.act]
  · change D'.tau (g.1 v) * x + D'.act (g.1 v) (x • g.2.x) = _
    rw [h'.act,h'.tau,Mark.smul_tau,Mark.smul_mu,LinearEquiv.symm_apply_apply,h.tau,map_smul,map_smul,smul_eq_mul]
    linear_combination (x * M.mu v (g.2.A.symm g.2.x)) * two_eq
  · change D'.form (g.1 v) (g.1 v) = ((D.root v + D.sign v) * D.root v) • g.2.x + g.2.A (D.form v v)
    rw [h'.form,Mark.smul_q,LinearEquiv.symm_apply_apply,h.form,h.q_value,add_comm]

theorem coeff_twice (c : Coeffs d) : c + c = 0 := by
  funext p; exact vec_twice _

/-- Marken mit Ursprung. -/
abbrev Pointed (d k : ℕ) := {M : Mark d k // M.Good} × Coeffs d

instance goodAction : MulAction (First d × Turn k) {M : Mark d k // M.Good} where
  smul g M := ⟨g • M.1,Mark.good_smul g M.2⟩
  one_smul M := Subtype.ext (one_smul _ M.1)
  mul_smul g h M := Subtype.ext (mul_smul g h M.1)

/-- Zwei Links-Klassen stimmen genau bei gleicher Bahn überein. -/
theorem link_iff {D D' : Datum (Vec d) (Vec k)} {M M' : Mark d k} {c c' : Coeffs d}
    (hD : D.Closed) (hP : D.Proper) (hD' : D'.Closed) (hf : D.Flat) (hf' : D'.Flat)
    (h : Carries D M c) (h' : Carries D' M' c') :
    Nonempty (Link 0 D D') ↔ ∃ g : First d × Turn k, g • M = M' ∧ changeCoeffs g.1 1 c + c' ∈ M'.slack := by
  have key : ∀ g : First d × Turn k, g • M = M' → ∀ G : Vec d → Vec d, (∀ v, G v = g.1 v) →
      (D.Slack (fun v => D'.top (G v) (G v) + D.top v v) ↔ changeCoeffs g.1 1 c + c' ∈ M'.slack) := by
    rintro g rfl G hG
    let c'' : Coeffs d := changeCoeffs g.1⁻¹ 1 c'
    have hc : changeCoeffs g.1 1 (c + c'') = changeCoeffs g.1 1 c + c' := by
      rw [map_add]; congr 1
      apply Binary.Third.diag_injective
      funext v
      rw [Mark.diag_change,Mark.diag_change]
      change diag c' (g.1 (g.1.symm v)) = _
      rw [LinearEquiv.apply_symm_apply]
    rw [← hc,Mark.slack_smul,← h.slack_iff]
    have e : ∀ v ∈ D.still, D'.top (G v) (G v) + D.top v v = toField (diag (c + c'') v) := by
      intro v hv
      have h1 : g.1 v ∈ D'.still := by
        rw [h'.still_iff,Mark.smul_still,LinearEquiv.symm_apply_apply,← h.still_iff]; exact hv
      rw [hG,h'.top _ h1,h.top v hv,Binary.Third.diag_add,map_add,Mark.diag_change,add_comm]; rfl
    exact ⟨fun a => a.congr fun v hv => (e v hv).symm,fun a => a.congr e⟩
  constructor
  · rintro ⟨L⟩
    obtain ⟨g,hg,hg'⟩ := L.element h h'
    exact ⟨g,hg,(key g hg L.g (fun v => (hg' v).symm)).mp (L.origin hD hP hD' hf hf')⟩
  · rintro ⟨g,rfl,hs⟩
    obtain ⟨L,hL⟩ := element_match g h h'
    exact L.link hD hP hD' hf hf' ((key g rfl _ hL).mpr hs)

/-- Gleichheit der Klassen in der letzten Schicht. -/
def sameClass (d k : ℕ) : Setoid (Pointed d k) where
  r x y := x.1 = y.1 ∧ x.2 + y.2 ∈ y.1.1.slack
  iseqv := {
    refl := fun x => ⟨rfl,by rw [coeff_twice]; exact zero_mem _⟩
    symm := fun {x y} h => ⟨h.1.symm,by rw [h.1,add_comm]; exact h.2⟩
    trans := fun {x y z} h l => ⟨h.1.trans l.1,by
      have h1 := add_mem (l.1 ▸ h.2) l.2
      have : x.2 + y.2 + (y.2 + z.2) = x.2 + z.2 := by
        rw [add_assoc,← add_assoc y.2,coeff_twice,zero_add]
      rwa [this] at h1⟩ }

abbrev Classes (d k : ℕ) := Quotient (sameClass d k)

instance classAction : MulAction (First d × Turn k) (Classes d k) where
  smul g := Quotient.map (fun x => (g • x.1,changeCoeffs g.1 1 x.2)) (by
    rintro x y ⟨h1,h2⟩
    refine ⟨by rw [h1],?_⟩
    change changeCoeffs g.1 1 x.2 + changeCoeffs g.1 1 y.2 ∈ (g • y.1.1).slack
    rw [← map_add]; exact (Mark.slack_smul g _).mpr h2)
  one_smul x := by
    induction x using Quotient.inductionOn with | _ x => ?_
    refine congrArg _ (Prod.ext (one_smul _ x.1) ?_)
    change changeCoeffs (1 : First d) 1 x.2 = x.2
    apply Binary.Third.diag_injective; funext v; rw [Mark.diag_change]; rfl
  mul_smul g h x := by
    induction x using Quotient.inductionOn with | _ x => ?_
    refine congrArg _ (Prod.ext (mul_smul g h x.1) ?_)
    change changeCoeffs (g.1 * h.1) 1 x.2 = changeCoeffs g.1 1 (changeCoeffs h.1 1 x.2)
    apply Binary.Third.diag_injective; funext v
    rw [Mark.diag_change,Mark.diag_change,Mark.diag_change]; rfl

theorem smul_mk (g : First d × Turn k) (x : Pointed d k) :
    g • (Quotient.mk (sameClass d k) x) = Quotient.mk (sameClass d k) (g • x.1,changeCoeffs g.1 1 x.2) := rfl

/-- Fall I wird durch Bahnen linearer Daten gezählt. -/
theorem fall_orbits (d k : ℕ) :
    Nat.card (FallTypes 0 d k) = Nat.card (MulAction.orbitRel.Quotient (First d × Turn k) (Classes d k)) := by
  choose D h1 h2 h3 h4 using fun x : Pointed d k => exists_carrier x.1.2 x.2
  let f : Pointed d k → FallTypes 0 d k := fun x => Quotient.mk _ ⟨D x,h1 x,h2 x⟩
  have hf : ∀ x y, f x = f y ↔ ∃ g : First d × Turn k, g • Quotient.mk (sameClass d k) x = Quotient.mk (sameClass d k) y := by
    intro x y
    have e1 : f x = f y ↔ Nonempty (Link 0 (D x) (D y)) := ⟨Quotient.exact,fun h => Quotient.sound h⟩
    rw [e1,link_iff (h1 x) (h2 x) (h1 y) (h3 x) (h3 y) (h4 x) (h4 y)]
    refine exists_congr fun g => ?_
    rw [smul_mk]
    constructor
    · rintro ⟨a,b⟩; exact Quotient.sound ⟨Subtype.ext a,b⟩
    · intro h
      have := Quotient.exact h
      exact ⟨congrArg Subtype.val this.1,this.2⟩
  let q : Pointed d k → MulAction.orbitRel.Quotient (First d × Turn k) (Classes d k) :=
    fun x => Quotient.mk _ (Quotient.mk (sameClass d k) x)
  have hq : ∀ x y, q x = q y ↔ ∃ g : First d × Turn k, g • Quotient.mk (sameClass d k) x = Quotient.mk (sameClass d k) y := by
    intro x y
    constructor
    · intro h
      obtain ⟨g,hg⟩ := (Quotient.exact h : MulAction.orbitRel _ _ _ _)
      exact ⟨g⁻¹,by rw [← hg]; exact inv_smul_smul _ _⟩
    · rintro ⟨g,hg⟩
      exact Quotient.sound (show MulAction.orbitRel _ _ _ _ from ⟨g⁻¹,by
        change g⁻¹ • Quotient.mk (sameClass d k) y = _
        rw [← hg]; exact inv_smul_smul _ _⟩)
  have sf : Function.Surjective f := by
    intro t
    induction t using Quotient.inductionOn with | _ E => ?_
    obtain ⟨N,T,c1,c2,c3⟩ := flatten E.2.1
    obtain ⟨c,hc⟩ := carries_of c1 c2
    have hp : (E.1.change N T).Proper := E.2.2
    let x : Pointed d k := (⟨_,hc.good c1 hp⟩,c)
    refine ⟨x,(Quotient.sound (show Nonempty (Link 0 _ _) from ?_) : (Quotient.mk (linkRel 0 d k) E) = _).symm⟩
    have h5 : Nonempty (Link 0 (E.1.change N T) (D x)) :=
      (link_iff c1 hp (h1 x) c2 (h3 x) hc (h4 x)).mpr ⟨1,one_smul _ _,by
        have e : changeCoeffs (1 : First d) 1 c = c := by
          apply Binary.Third.diag_injective; funext v; rw [Mark.diag_change]; rfl
        change changeCoeffs (1 : First d) 1 c + c ∈ _
        rw [e,coeff_twice]; exact zero_mem _⟩
    exact (linkRel 0 d k).trans (show (linkRel 0 d k).r E ⟨_,c1,hp⟩ from c3) (show (linkRel 0 d k).r ⟨_,c1,hp⟩ ⟨D x,h1 x,h2 x⟩ from h5)
  have sq : Function.Surjective q := by
    intro t
    induction t using Quotient.inductionOn with | _ y => ?_
    induction y using Quotient.inductionOn with | _ x => ?_
    exact ⟨x,rfl⟩
  let F : FallTypes 0 d k → MulAction.orbitRel.Quotient (First d × Turn k) (Classes d k) := fun t => q (sf t).choose
  have hF : ∀ x, F (f x) = q x := fun x => (hq _ _).mpr ((hf _ _).mp (sf (f x)).choose_spec)
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_,?_⟩)
  · intro s t h
    obtain ⟨x,rfl⟩ := sf s
    obtain ⟨y,rfl⟩ := sf t
    rw [hF,hF] at h
    exact (hf _ _).mpr ((hq _ _).mp h)
  · intro t
    obtain ⟨x,rfl⟩ := sq t
    exact ⟨f x,hF x⟩

end Gruppen2048.Chain
