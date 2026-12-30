module

public import Gruppen2048.MarkedPlane

/-!
Auf dem Kern der Linearform gibt es entweder ein hyperbolisches Paar oder
die Form verschwindet dort. Im zweiten Fall bleiben genau zwei Möglichkeiten
für die ganze alternierende Form, nämlich Rang 0 oder Rang 2.
-/

@[expose] public section

namespace Gruppen2048.Binary.Marked

variable {d n : ℕ}

def cls (p : Marked d) := Quotient.mk (markedRel d) p

theorem cls_eq (p q : Marked d) : cls p = cls q ↔
    ∃ g : BasisChange d, (∀ x, p.l x = q.l (g x)) ∧ ∀ x y, p.b x y = q.b (g x) (g y) :=
  Quotient.eq

theorem same_plane {p q : Marked (n+2)} {l r s b c} (hp : Plane p l r b) (hq : Plane q l s c)
    (j : BasisChange n) (hl : ∀ x, r x = s (j x)) (hb : ∀ x y, b x y = c (j x) (j y)) :
    cls p = cls q := by
  obtain ⟨e,he,be⟩ := hp
  obtain ⟨f,hf,bf⟩ := hq
  let g := e.symm.trans (((LinearEquiv.refl F (F × F)).prodCongr j).trans f)
  have hg (a z) : g (e (a,z)) = f (a,j z) := by
    unfold g
    rw [LinearEquiv.trans_apply, e.symm_apply_apply]
    rfl
  apply (cls_eq p q).mpr
  refine ⟨g, ?_, ?_⟩
  · intro x
    obtain ⟨⟨a,z⟩,rfl⟩ := e.surjective x
    rw [hg, he, hf, hl]
  · intro x y
    obtain ⟨⟨a,z⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective y
    rw [hg, hg, be, bf, hb]

theorem split_l (p : Marked (n+1)) :
    ∃ e : (F × Vec n) ≃ₗ[F] Vec (n+1), ∀ a z, p.l (e (a,z)) = a := by
  obtain ⟨v,hv⟩ := p.exists_one
  let s := (LinearMap.id : F →ₗ[F] F).smulRight v
  have hs (a : F) : p.l (s a) = a := by
    change p.l (a • v) = a
    rw [map_smul, hv, smul_eq_mul, mul_one]
  obtain ⟨e,j,he,hj⟩ := ScalarUpper.split_map (n := n) p.l s hs (by rw [Module.finrank_self])
  exact ⟨e, fun a z => by rw [he, map_add, hs, hj, add_zero]⟩

theorem same_zero (p q : Marked (n+1)) (hp : ∀ x y, p.b x y = 0)
    (hq : ∀ x y, q.b x y = 0) : cls p = cls q := by
  obtain ⟨e,he⟩ := p.split_l
  obtain ⟨f,hf⟩ := q.split_l
  refine (cls_eq p q).mpr ⟨e.symm.trans f, ?_, fun x y => (hp x y).trans (hq _ _).symm⟩
  intro x
  obtain ⟨⟨a,z⟩,rfl⟩ := e.surjective x
  rw [LinearEquiv.trans_apply, e.symm_apply_apply, he, hf]

def HasCode (p : Marked (n+2)) : Bool ⊕ MarkedTypes n → Prop
  | .inl false => ∀ x y, p.b x y = 0
  | .inl true => Plane p Prod.fst 0 (fun _ _ => 0)
  | .inr c => ∃ r : Marked n, cls r = c ∧ Plane p 0 r.l r.b

theorem code_eq (p q : Marked (n+2)) (c) (hp : p.HasCode c) (hq : q.HasCode c) :
    cls p = cls q := by
  rcases c with (_|_) | c
  · exact same_zero p q hp hq
  · exact same_plane (l := Prod.fst) (r := 0) (s := 0) (b := fun _ _ => 0) (c := fun _ _ => 0)
      hp hq (LinearEquiv.refl _ _) (fun _ => rfl) (fun _ _ => rfl)
  · obtain ⟨r,hr,h₁⟩ := hp
    obtain ⟨s,hs,h₂⟩ := hq
    obtain ⟨g,hl,hb⟩ := (cls_eq r s).mp (hr.trans hs.symm)
    exact same_plane h₁ h₂ g hl hb

theorem has_code (p : Marked (n+2)) : ∃ c, p.HasCode c := by
  by_cases hx : ∃ x y, p.l x = 0 ∧ p.l y = 0 ∧ p.b x y = 1
  · obtain ⟨x,y,hx,hy,hxy⟩ := hx
    obtain ⟨j,_,hs⟩ := p.split x y hxy
    have hne : p.l.comp j ≠ 0 := by
      intro hz
      obtain ⟨e,he,_⟩ := hs
      apply p.ne
      refine LinearMap.ext fun v => ?_
      obtain ⟨⟨a,z⟩,rfl⟩ := e.surjective v
      rw [he,hx,hy,hz]
      simp
    let r : Marked n := ⟨_,hne,fun z w => p.b (j z) (j w),
      fun z w u => by rw [map_add, p.add], fun z w => p.symm _ _, fun z => p.alt _⟩
    refine ⟨.inr (cls r),r,rfl,?_⟩
    have h0 : (fun a : F × F => a.1 * p.l x + a.2 * p.l y) = 0 := by funext a; simp [hx,hy]
    rw [h0] at hs
    exact hs
  have ker (x y) (h : p.l x = 0) (k : p.l y = 0) : p.b x y = 0 := by
    by_contra hn
    exact hx ⟨x,y,h,k,bitOne hn⟩
  obtain ⟨v,hv⟩ := p.exists_one
  have lin (x y) (hy : p.l y = 0) : p.b x y = p.l x * p.b v y := by
    have h := ker (x - p.l x • v) y (by simp [hv]) hy
    change p.form y (x - p.l x • v) = 0 at h
    rw [map_sub, map_smul] at h
    exact sub_eq_zero.mp h
  by_cases hk : ∃ y, p.l y = 0 ∧ p.b v y = 1
  · obtain ⟨y,hy,hvy⟩ := hk
    obtain ⟨j,hj,hs⟩ := p.split v y hvy
    have hz (z) : p.l (j z) = 0 := by
      have h := (hj z).2
      rw [lin (j z) y hy, hvy, mul_one] at h
      exact h
    have h0 : (fun a : F × F => a.1 * p.l v + a.2 * p.l y) = Prod.fst :=
      by funext a; simp [hv,hy]
    have h1 : p.l.comp j = 0 := LinearMap.ext hz
    have h2 : (fun z w => p.b (j z) (j w)) = fun _ _ => 0 :=
      funext fun z => funext fun w => ker _ _ (hz z) (hz w)
    rw [h0,h1,h2] at hs
    exact ⟨.inl true,hs⟩
  have hv0 (x) : p.b v x = 0 := by
    by_contra hn
    refine hk ⟨x - p.l x • v, by simp [hv], ?_⟩
    rw [p.symm]
    change p.form v (x - p.l x • v) = 1
    rw [map_sub, map_smul, show p.form v v = 0 from p.alt v, smul_zero, sub_zero]
    exact (p.symm x v).trans (bitOne hn)
  refine ⟨.inl false, ?_⟩
  intro x y
  have h := lin x (y - p.l y • v) (by simp [hv])
  rw [p.symm x, hv0, mul_zero] at h
  change p.form x (y - p.l y • v) = 0 at h
  rw [map_sub, map_smul, show p.form x v = 0 from hv0 x, smul_zero, sub_zero] at h
  exact (p.symm x y).trans h

theorem step (n : ℕ) : Nat.card (MarkedTypes (n+2)) ≤ 2 + Nat.card (MarkedTypes n) := by
  let code : MarkedTypes (n+2) → Bool ⊕ MarkedTypes n := fun t => (has_code t.out).choose
  have hinj : Function.Injective code := by
    intro x y he
    have hx : HasCode x.out (code x) := (has_code x.out).choose_spec
    have hy : HasCode y.out (code y) := (has_code y.out).choose_spec
    rw [he] at hx
    exact x.out_eq.symm.trans ((code_eq x.out y.out _ hx hy).trans y.out_eq)
  have hc := Nat.card_le_card_of_injective code hinj
  rwa [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hc

theorem one_zero (p : Marked 1) (x y) : p.b x y = 0 := by
  obtain ⟨e,_⟩ := split_l (n := 0) p
  have he (v : Vec 1) : v = 0 ∨ v = e (1,0) := by
    obtain ⟨⟨a,z⟩,rfl⟩ := e.surjective v
    rw [Subsingleton.elim z 0]
    by_cases h : a = 0
    · left; subst a; exact map_zero e
    · exact Or.inr (by rw [bitOne h])
  rcases he x with rfl | rfl
  · exact p.zero_left _
  rcases he y with rfl | rfl
  · rw [p.symm, p.zero_left]
  exact p.alt _

theorem upper (d : ℕ) : Nat.card (MarkedTypes d) ≤ d := by
  induction d using Nat.twoStepInduction with
  | zero =>
    have : IsEmpty (MarkedTypes 0) := ⟨fun a => by
      obtain ⟨x,hx⟩ := a.out.exists_one
      rw [Subsingleton.elim x 0, map_zero] at hx
      exact zero_ne_one hx⟩
    simp
  | one =>
    let f : MarkedTypes 1 → Fin 1 := fun _ => 0
    have inj : Function.Injective f := by
      intro a b _
      exact a.out_eq.symm.trans ((same_zero a.out b.out a.out.one_zero b.out.one_zero).trans b.out_eq)
    simpa using Nat.card_le_card_of_injective f inj
  | more n h _ => exact (step n).trans (by omega)

end Gruppen2048.Binary.Marked
