module

public import Gruppen2048.FifthWalk

/-! Abstieg mit eigenständigen Zuständen. Ein Zustand ist eine Liste affiner Abbildungen auf einem Modul
(ℤ/4)^a × (ℤ/2)^(n-a); er hängt nicht mehr vom Paar ab. Gleiche Zustände werden nur einmal gezählt. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.State

open Descent

/-! ### Bahnen auf Teilmengen eines beliebigen Raums -/

section Orbits

variable {Γ X : Type} [Group Γ] [MulAction Γ X]

def Cnt (H : Subgroup Γ) (S : Set X) (n : ℕ) : Prop :=
  ∃ l : List X, l.length = n ∧ (∀ x ∈ l, x ∈ S) ∧ l.Pairwise (fun x y => ∀ g ∈ H, g•x ≠ y) ∧
    ∀ y ∈ S, ∃ x ∈ l, ∃ g ∈ H, g•x = y

theorem Cnt.union {H : Subgroup Γ} {S S₁ S₂ : Set X} {a b : ℕ} (h₁ : Cnt H S₁ a) (h₂ : Cnt H S₂ b)
    (hu : ∀ x, x ∈ S ↔ x ∈ S₁ ∨ x ∈ S₂) (hd : ∀ x ∈ S₁, x ∉ S₂) (hs : ∀ g ∈ H, ∀ x ∈ S₁, g•x ∈ S₁) :
    Cnt H S (a+b) := by
  obtain ⟨l₁,rfl,m₁,p₁,c₁⟩ := h₁
  obtain ⟨l₂,rfl,m₂,p₂,c₂⟩ := h₂
  refine ⟨l₁++l₂,List.length_append,fun x hx => (hu x).mpr ((List.mem_append.mp hx).imp (m₁ x) (m₂ x)),
    List.pairwise_append.mpr ⟨p₁,p₂,fun x hx y hy g hg he => hd _ (hs g hg x (m₁ x hx)) (he ▸ m₂ y hy)⟩,?_⟩
  intro y hy
  rcases (hu y).mp hy with h | h
  · obtain ⟨x,hx,h⟩ := c₁ y h; exact ⟨x,List.mem_append_left _ hx,h⟩
  · obtain ⟨x,hx,h⟩ := c₂ y h; exact ⟨x,List.mem_append_right _ hx,h⟩

theorem Cnt.shrink {H K : Subgroup Γ} {S S₁ : Set X} {n : ℕ} (h : Cnt (H ⊓ K) S₁ n) (hsub : S₁ ⊆ S)
    (hK : ∀ g ∈ H, ∀ x ∈ S₁, g•x ∈ S₁ → g ∈ K) (hcov : ∀ y ∈ S, ∃ x ∈ S₁, ∃ g ∈ H, g•x = y) :
    Cnt H S n := by
  obtain ⟨l,hl,hm,hp,hc⟩ := h
  refine ⟨l,hl,fun x hx => hsub (hm x hx),?_,?_⟩
  · refine hp.imp_of_mem fun {x y} hx hy h g hg he => h g ⟨hg,hK g hg x (hm x hx) (he ▸ hm y hy)⟩ he
  · intro y hy
    obtain ⟨z,hz,g,hg,rfl⟩ := hcov y hy
    obtain ⟨x,hx,k,hk,rfl⟩ := hc z hz
    exact ⟨x,hx,g*k,mul_mem hg hk.1,mul_smul g k x⟩

/-- Setzt eine Teilmenge fest. -/
def fixS (S : Set X) : Subgroup Γ where
  carrier := {g | ∀ x, x ∈ S ↔ g•x ∈ S}
  one_mem' := fun x => by rw [one_smul]
  mul_mem' := fun {a b} ha hb x => by rw [mul_smul]; exact (hb x).trans (ha _)
  inv_mem' := fun {a} ha x => by have := ha (a⁻¹•x); rw [smul_inv_smul] at this; exact this.symm

theorem mem_fixS {S : Set X} {g : Γ} : g ∈ fixS S ↔ ∀ x, x ∈ S ↔ g•x ∈ S := Iff.rfl

/-- Wirkung auf der Teilmenge. -/
def onS (S : Set X) : fixS (Γ := Γ) S →* Equiv.Perm S where
  toFun g := {
    toFun := fun x => ⟨g.1•x.1,(g.2 _).mp x.2⟩
    invFun := fun x => ⟨g.1⁻¹•x.1,((fixS S).inv_mem g.2 _).mp x.2⟩
    left_inv := fun x => Subtype.ext (inv_smul_smul _ _)
    right_inv := fun x => Subtype.ext (smul_inv_smul _ _) }
  map_one' := Equiv.ext fun x => Subtype.ext (one_smul _ _)
  map_mul' := fun a b => Equiv.ext fun x => Subtype.ext (mul_smul a.1 b.1 x.1)

theorem onS_val (S : Set X) (g : fixS (Γ := Γ) S) (x : S) : ((onS S g) x).1 = g.1•x.1 := rfl

end Orbits

theorem Half.map {Γ Δ : Type} [Group Γ] [Group Δ] (π : Γ →* Δ) : ∀ l : List Γ, Half l → Half (l.map π)
  | [],_ => trivial
  | g::l,h => by
    refine ⟨Half.map π l h.1,fun d hd => ?_⟩
    have e (l : List Γ) : cl (l.map π) = (cl l).map π := by
      rw [cl,cl,MonoidHom.map_closure]; congr 1; ext x; simp
    rw [← List.map_cons,e] at hd
    obtain ⟨k,hk,rfl⟩ := hd
    rw [e]
    refine (h.2 k hk).imp (fun h => ⟨k,h,rfl⟩) fun h => ⟨_,h,by rw [map_mul,map_inv]⟩

theorem cl_map {Γ Δ : Type} [Group Γ] [Group Δ] (π : Γ →* Δ) (l : List Γ) : cl (l.map π) = (cl l).map π := by
  rw [cl,cl,MonoidHom.map_closure]; congr 1; ext x; simp

theorem Half.attach {Γ : Type} [Group Γ] (H : Subgroup Γ) : ∀ l : List H, Half (l.map H.subtype) → Half l
  | [],_ => trivial
  | g::l,h => by
    refine ⟨Half.attach H l h.1,fun d hd => ?_⟩
    have hd' : H.subtype d ∈ cl ((g::l).map H.subtype) := by rw [cl_map]; exact ⟨d,hd,rfl⟩
    have back (y : H) (hy : H.subtype y ∈ cl (l.map H.subtype)) : y ∈ cl l := by
      rw [cl_map] at hy; obtain ⟨z,hz,he⟩ := hy; exact H.subtype_injective he ▸ hz
    exact (h.2 _ hd').imp (back d) fun h => back _ (by rw [map_mul,map_inv]; exact h)

/-! ### Zustände -/

section Sem

variable {Γ X M : Type} [Group Γ] [MulAction Γ X] [AddCommGroup M]

/-- g wirkt über q als die affine Abbildung e. -/
def Aff (n : ℕ) (f : ℕ → M) (q : M → X) (e : Elt) (g : Γ) : Prop :=
  ∃ θ : M →+ M, e.1.length = n ∧ (∀ j < n, θ (f j) = valM n f (e.1.getD j (0,0))) ∧ ∀ m, g•q m = q (θ m + valM n f e.2)

theorem lin_val {n a : ℕ} {f : ℕ → M} (hM : Model M n a f) {T : List Vec} (θ : M →+ M) (hl : T.length = n)
    (h : ∀ j < n, θ (f j) = valM n f (T.getD j (0,0))) (u : Vec) : θ (valM n f u) = valM n f (Descent.comb T u.1 u.2) := by
  rw [comb_sum hM.four,valM,map_sum,hl]
  exact Finset.sum_congr rfl fun j hj => by rw [map_nsmul,h j (Finset.mem_range.mp hj)]

theorem Aff.comp {n a : ℕ} {f : ℕ → M} (hM : Model M n a f) {q : M → X} {e x : Elt} {g h : Γ} (he : Aff n f q e g)
    (hx : Aff n f q x h) : Aff n f q (Descent.comp e x) (g*h) := by
  obtain ⟨θ,l1,h1,h2⟩ := he
  obtain ⟨η,l2,h3,h4⟩ := hx
  refine ⟨θ.comp η,by rw [Descent.comp,List.length_map,l2],fun j hj => ?_,fun m => ?_⟩
  · have hj' : j < x.1.length := l2 ▸ hj
    rw [AddMonoidHom.comp_apply,h3 j hj,lin_val hM θ l1 h1]
    simp [Descent.comp,List.getD_eq_getElem?_getD,hj']
  · rw [mul_smul,h4,h2,map_add,lin_val hM θ l1 h1 x.2,Descent.comp,valM_plus hM.four,← add_assoc]; rfl

end Sem

/-- Aussage eines Zustands: die Gruppe hat auf jedem Modell genau c Bahnen. -/
def St (n a : ℕ) (es : List Elt) (c : ℕ) : Prop :=
  ∀ (Γ X M : Type) [Group Γ] [MulAction Γ X] [AddCommGroup M] (f : ℕ → M) (_ : Model M n a f) (q : M → X)
    (_ : Function.Injective q) (gs : List Γ), List.Forall₂ (Aff n f q) es gs → Half gs →
    (∀ g ∈ gs, g ∈ fixS (Set.range q)) → Cnt (cl gs) (Set.range q) c

/-- Es genügt, die Wirkung als Permutationen zu betrachten. -/
theorem St.of_perm {n a : ℕ} {es : List Elt} {c : ℕ}
    (h : ∀ (X M : Type) [AddCommGroup M] (f : ℕ → M) (_ : Model M n a f) (q : M → X)
      (_ : Function.Bijective q) (gs : List (Equiv.Perm X)), List.Forall₂ (Aff n f q) es gs → Half gs →
      Cnt (cl gs) (Set.univ : Set X) c) : St n a es c := by
  intro Γ X M _ _ _ f hM q hq gs hr hh hS
  let S := Set.range q
  let gs₀ : List (fixS (Γ := Γ) S) := gs.pmap Subtype.mk hS
  have h0 : gs₀.map (fixS (Γ := Γ) S).subtype = gs := by
    simp [gs₀,List.map_pmap]
  let q' : M → S := fun m => ⟨q m,m,rfl⟩
  have hq' : Function.Bijective q' := ⟨fun a b h => hq (congrArg Subtype.val h),fun ⟨x,m,hm⟩ => ⟨m,Subtype.ext hm⟩⟩
  have hr' : List.Forall₂ (Aff n f q') es (gs₀.map (onS S)) := by
    rw [List.forall₂_map_right_iff]
    rw [← h0,List.forall₂_map_right_iff] at hr
    exact hr.imp fun e g ⟨θ,h1,h2,h3⟩ => ⟨θ,h1,h2,fun m => Subtype.ext (h3 m)⟩
  obtain ⟨l,hl,-,hp,hc⟩ := h S M f hM q' hq' _ hr' (Half.map _ _ (Half.attach _ _ (h0.symm ▸ hh)))
  have e1 : cl gs = (cl gs₀).map (fixS (Γ := Γ) S).subtype := by rw [← cl_map,h0]
  refine ⟨l.map Subtype.val,by rw [List.length_map,hl],?_,?_,?_⟩
  · intro x hx; obtain ⟨y,-,rfl⟩ := List.mem_map.mp hx; exact y.2
  · rw [List.pairwise_map]
    refine hp.imp fun {x y} h g hg he => ?_
    rw [e1] at hg
    obtain ⟨k,hk,rfl⟩ := hg
    exact h (onS S k) (by rw [cl_map]; exact ⟨k,hk,rfl⟩) (Subtype.ext he)
  · intro y hy
    obtain ⟨x,hx,g,hg,he⟩ := hc ⟨y,hy⟩ (Set.mem_univ _)
    rw [cl_map] at hg
    obtain ⟨k,hk,rfl⟩ := hg
    exact ⟨x.1,List.mem_map_of_mem hx,k.1,by rw [e1]; exact ⟨k,hk,rfl⟩,congrArg Subtype.val he⟩

/-! ### Weglassen trivialer Abbildungen -/

def unitRows : ℕ → ℕ → List Vec → Bool
  | _,b,[] => true
  | 0,_,_::_ => false
  | k+1,b,r::rs => (Nat.beq r.1 b && Nat.beq r.2 0) && unitRows k (2*b) rs
def still (n : ℕ) (e : Elt) : Bool := (Nat.beq e.2.1 0 && Nat.beq e.2.2 0) && unitRows n 1 e.1

theorem unitRows_get : ∀ (k b : ℕ) (rs : List Vec), unitRows k b rs = true → ∀ j < rs.length, rs.getD j (0,0) = (b*2^j,0)
  | _,_,[],_,_,h => absurd h (Nat.not_lt_zero _)
  | 0,_,_::_,h,_,_ => absurd h Bool.false_ne_true
  | k+1,b,r::rs,h,j,hj => by
    simp only [unitRows,Bool.and_eq_true] at h
    cases j with
    | zero =>
      rw [List.getD_cons_zero,pow_zero,mul_one]
      exact Prod.ext (Nat.eq_of_beq_eq_true h.1.1) (Nat.eq_of_beq_eq_true h.1.2)
    | succ j =>
      rw [List.getD_cons_succ,unitRows_get k (2*b) rs h.2 j (Nat.lt_of_succ_lt_succ hj),pow_succ]
      congr 1; ring

theorem still_one {X M : Type} [AddCommGroup M] {n a : ℕ} {f : ℕ → M} (hM : Model M n a f) {q : M → X}
    (hq : Function.Bijective q) {e : Elt} {g : Equiv.Perm X} (h : still n e = true) (hg : Aff n f q e g) : g = 1 := by
  obtain ⟨θ,h1,h2,h3⟩ := hg
  simp only [still,Bool.and_eq_true] at h
  have hv : e.2 = (0,0) := Prod.ext (Nat.eq_of_beq_eq_true h.1.1) (Nat.eq_of_beq_eq_true h.1.2)
  have hθ : ∀ m, θ m = m := by
    intro m
    obtain ⟨u,rfl⟩ := hM.surj m
    rw [valM,map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [map_nsmul,h2 j hj,unitRows_get _ _ _ h.2 j (h1.symm ▸ hj),one_mul,valM_unit hj]
  refine Equiv.ext fun x => ?_
  obtain ⟨m,rfl⟩ := hq.2 x
  have := h3 m
  rw [hθ,hv,valM_zero,add_zero] at this
  exact this

def trim (n : ℕ) (es : List Elt) : List Elt := es.filter fun e => !still n e

theorem St.trim {n a : ℕ} {es : List Elt} {c : ℕ} (h : St n a (trim n es) c) : St n a es c := by
  refine St.of_perm fun X M _ f hM q hq gs hr hh => ?_
  have key : ∀ (es : List Elt) (gs : List (Equiv.Perm X)), List.Forall₂ (Aff n f q) es gs → Half gs →
      ∃ gs', List.Forall₂ (Aff n f q) (State.trim n es) gs' ∧ Half gs' ∧ cl gs' = cl gs := by
    intro es gs hr
    induction hr with
    | nil => exact fun _ => ⟨[],.nil,trivial,rfl⟩
    | @cons e g es gs he _ ih =>
      intro hh
      obtain ⟨gs',h1,h2,h3⟩ := ih hh.1
      cases hs : still n e
      · refine ⟨g::gs',?_,⟨h2,?_⟩,?_⟩
        · simp only [State.trim,List.filter_cons,hs,Bool.not_false,if_true]; exact .cons he h1
        · have e1 : cl (g::gs') = cl (g::gs) := le_antisymm (cl_le (head_mem g gs) (h3.le.trans (cl_mono g gs)))
            (cl_le (head_mem g gs') (h3.ge.trans (cl_mono g gs')))
          rw [e1,h3]; exact hh.2
        · exact le_antisymm (cl_le (head_mem g gs) (h3.le.trans (cl_mono g gs)))
            (cl_le (head_mem g gs') (h3.ge.trans (cl_mono g gs')))
      · refine ⟨gs',by simp only [State.trim,List.filter_cons,hs]; exact h1,h2,h3.trans ?_⟩
        refine le_antisymm (cl_mono g gs) (cl_le ?_ le_rfl)
        rw [still_one hM hq hs he]; exact one_mem _
  obtain ⟨gs',h1,h2,h3⟩ := key es gs hr hh
  have := h _ X M f hM q hq.1 gs' h1 h2 fun g _ => by
    rw [hq.2.range_eq]; exact fun x => ⟨fun _ => Set.mem_univ _,fun _ => Set.mem_univ _⟩
  rwa [hq.2.range_eq,h3] at this

/-- Triviale Gruppe: jeder Punkt ist eine Bahn. -/
theorem St.done (n a : ℕ) : St n a [] (2^(n+a)) := by
  refine St.of_perm fun X M _ f hM q hq gs hr _ => ?_
  cases hr
  have hb : cl ([] : List (Equiv.Perm X)) = ⊥ := by simp [cl]
  let v (k : Fin (2^(n+a))) : Vec := (k.val % 2^n,k.val >>> n)
  have ht (k : Fin (2^(n+a))) (L : ℕ) (hL : L < n+a) : tb n L (v k) = k.val.testBit L := by
    by_cases h : L < n
    · rw [tb_lo h]; simp [v,Nat.testBit_mod_two_pow,h]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
      rw [tb_hi]; simp [v,Nat.testBit_shiftRight]
  have hvi : Function.Injective fun k => q (valM n f (v k)) := by
    intro k l h
    refine Fin.ext (Nat.eq_of_testBit_eq fun L => ?_)
    by_cases hL : L < n+a
    · rw [← ht k L hL,← ht l L hL]; exact hM.inj _ _ (hq.1 h) L hL
    · have hp := Nat.pow_le_pow_right two_pos (not_lt.mp hL)
      rw [Nat.testBit_lt_two_pow (k.2.trans_le hp),Nat.testBit_lt_two_pow (l.2.trans_le hp)]
  refine ⟨List.ofFn fun k => q (valM n f (v k)),List.length_ofFn,fun _ _ => Set.mem_univ _,?_,?_⟩
  · rw [List.pairwise_ofFn]
    intro i j hij g hg he
    rw [hb,Subgroup.mem_bot] at hg
    rw [hg,one_smul] at he
    exact absurd (hvi he) hij.ne
  · intro y _
    obtain ⟨m,rfl⟩ := hq.2 y
    obtain ⟨u,rfl⟩ := hM.surj m
    have hlt : u.1 % 2^n + 2^n * (u.2 % 2^a) < 2^(n+a) := by
      have h1 := Nat.mod_lt u.1 (Nat.two_pow_pos n); have h2 := Nat.mod_lt u.2 (Nat.two_pow_pos a)
      rw [pow_add]
      calc _ < 2^n + 2^n * (u.2 % 2^a) := Nat.add_lt_add_right h1 _
        _ = 2^n * (u.2 % 2^a + 1) := by ring
        _ ≤ 2^n * 2^a := Nat.mul_le_mul_left _ h2
    refine ⟨_,List.mem_ofFn.mpr ⟨⟨_,hlt⟩,rfl⟩,1,one_mem _,?_⟩
    rw [one_smul]; congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    have e1 : (u.1 % 2^n + 2^n * (u.2 % 2^a)) % 2^n = u.1 % 2^n := by rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
    have e2 : (u.1 % 2^n + 2^n * (u.2 % 2^a)) >>> n = u.2 % 2^a := by
      rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos n),
        Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos n)),zero_add]
    simp only [v,e1,e2,row,Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and]
    by_cases hja : j < a
    · simp [hja]
    · have h2 := hM.two j hj (not_lt.mp hja)
      have t : ∀ b c d, (lift4 b c).val • f j = (lift4 b d).val • f j := by
        have h3 : 3 • f j = 1 • f j := by rw [succ_nsmul,two_smul,h2,zero_add,one_smul]
        have h4 : 2 • f j = 0 • f j := by rw [two_smul,h2,zero_smul]
        intro b c d
        cases b <;> cases c <;> cases d <;> first | rfl | exact h3 | exact h3.symm | exact h4 | exact h4.symm
      exact t _ _ _

end Gruppen2048.Fifth.State
