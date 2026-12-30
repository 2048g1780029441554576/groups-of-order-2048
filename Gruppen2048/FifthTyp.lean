module

public import Gruppen2048.FifthPair
public import Gruppen2048.FifthFull

/-! Die drei Moduln der Ordnung acht mit Fahne N₀ > P₃ > P₄ in einheitlicher Form: x·a = a + (χp(x)ν(a)+χn(x)μ(a))z. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext Descent State
open scoped commutatorElement

structure Typ (A : Type) [AddCommGroup A] where
  E : Md A
  z : A
  μ : A →+ ZMod 2
  ν : A →+ ZMod 2
  pm : ℕ
  pn : ℕ
  zq : ℕ
  tw : Bool
  mat : ℕ → ℕ → ℕ → ℕ

variable {A : Type} [AddCommGroup A]

theorem z2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- c·z -/
def Typ.zs (t : Typ A) (c : ZMod 2) : A := c.val • t.z

structure Typ.Core (t : Typ A) : Prop where
  z0 : t.z ≠ 0
  zz : t.z + t.z = 0
  mz : t.μ t.z = 0
  nz : t.ν t.z = 0
  fix : ∀ a, t.μ a = 0 → t.ν a = 0 → a = 0 ∨ a = t.z
  top : ∃ a, t.μ a = 1 ∧ t.ν a = 0
  mid : ∃ a, t.μ a = 0 ∧ t.ν a = 1
  cyc : t.tw = false → ∀ a, a + a = t.zs (t.ν a)
  flat : t.tw = true → ∀ a, t.μ a = 0 → a + a = 0

section
variable {t : Typ A} (h : t.Core)
include h

theorem Typ.Core.zs_add (a b : ZMod 2) : t.zs (a+b) = t.zs a + t.zs b := by
  have h1 : t.zs 0 = 0 := by simp [Typ.zs]
  have h2 : t.zs 1 = t.z := by simp [Typ.zs,ZMod.val_one]
  have h3 : (1:ZMod 2)+1 = 0 := by decide
  rcases z2 a with rfl | rfl <;> rcases z2 b with rfl | rfl <;> simp only [add_zero,zero_add,h1,h2,h3,h.zz]

omit h in
theorem Typ.zs_zero (t : Typ A) : t.zs 0 = 0 := by simp [Typ.zs]
omit h in
theorem Typ.zs_one (t : Typ A) : t.zs 1 = t.z := by simp [Typ.zs,ZMod.val_one]

theorem Typ.Core.zs_inj {a b : ZMod 2} (e : t.zs a = t.zs b) : a = b := by
  rcases z2 a with rfl | rfl <;> rcases z2 b with rfl | rfl <;> simp only [t.zs_zero,t.zs_one] at e ⊢
  · exact absurd e.symm h.z0
  · exact absurd e h.z0

theorem Typ.Core.mzs (c : ZMod 2) : t.μ (t.zs c) = 0 ∧ t.ν (t.zs c) = 0 := by
  rcases z2 c with rfl | rfl <;> simp only [t.zs_zero,t.zs_one,map_zero,h.mz,h.nz,and_self]

theorem Typ.Core.zs_self (c : ZMod 2) : t.zs c + t.zs c = 0 := by
  rw [← h.zs_add]; rcases z2 c with rfl | rfl <;> [skip; rw [show (1:ZMod 2)+1 = 0 by decide]] <;> simp [t.zs_zero]

/-- Ein Element, das μ und ν verschwinden lässt, ist ein Vielfaches von z. -/
theorem Typ.Core.ex_zs {a : A} (h1 : t.μ a = 0) (h2 : t.ν a = 0) : ∃ c, a = t.zs c := by
  rcases h.fix a h1 h2 with e | e
  · exact ⟨0,by rw [t.zs_zero,e]⟩
  · exact ⟨1,by rw [t.zs_one,e]⟩

/-- Zusatzabbildung a ↦ (sν+tμ)(a)·z. -/
def Typ.add' (t : Typ A) (h : t.Core) (s u : ZMod 2) : A →+ A where
  toFun a := t.zs (s*t.ν a + u*t.μ a)
  map_zero' := by simp [t.zs_zero]
  map_add' a b := by rw [← h.zs_add]; congr 1; rw [map_add,map_add]; ring

/-- U(s,u): a ↦ a + (sν+uμ)(a)·z. -/
def Typ.U (t : Typ A) (h : t.Core) (s u : ZMod 2) : AddAut A where
  toFun a := a + t.zs (s*t.ν a + u*t.μ a)
  invFun a := a + t.zs (s*t.ν a + u*t.μ a)
  left_inv a := by
    change (a + _) + t.zs (s*t.ν (a+_) + u*t.μ (a+_)) = a
    rw [map_add,map_add,(h.mzs _).1,(h.mzs _).2,add_zero,add_zero,add_assoc,h.zs_self,add_zero]
  right_inv a := by
    change (a + _) + t.zs (s*t.ν (a+_) + u*t.μ (a+_)) = a
    rw [map_add,map_add,(h.mzs _).1,(h.mzs _).2,add_zero,add_zero,add_assoc,h.zs_self,add_zero]
  map_add' a b := by
    rw [map_add,map_add]
    have : s*(t.ν a+t.ν b)+u*(t.μ a+t.μ b) = (s*t.ν a+u*t.μ a)+(s*t.ν b+u*t.μ b) := by ring
    rw [this,h.zs_add]; abel

omit h in
theorem Typ.U_apply (t : Typ A) (h : t.Core) (s u : ZMod 2) (a : A) : t.U h s u a = a + t.zs (s*t.ν a + u*t.μ a) := rfl

theorem Typ.Core.U_keep (s u : ZMod 2) (a : A) : t.μ (t.U h s u a) = t.μ a ∧ t.ν (t.U h s u a) = t.ν a := by
  rw [t.U_apply,map_add,map_add,(h.mzs _).1,(h.mzs _).2,add_zero,add_zero]; exact ⟨rfl,rfl⟩

theorem Typ.Core.U_mul (s u s' u' : ZMod 2) : t.U h s u * t.U h s' u' = t.U h (s+s') (u+u') := by
  refine AddEquiv.ext fun a => ?_
  change t.U h s u (t.U h s' u' a) = _
  obtain ⟨h1,h2⟩ := h.U_keep s' u' a
  rw [t.U_apply h s u,h1,h2,t.U_apply,t.U_apply,add_assoc,← h.zs_add]; congr 2; ring

theorem Typ.Core.U_zero : t.U h 0 0 = 1 := by
  refine AddEquiv.ext fun a => ?_
  rw [t.U_apply]; simp [t.zs_zero]

/-- Aus zwei Charakteren gebildete Wirkung. -/
def Typ.phi (t : Typ A) (h : t.Core) {Q : Type} [Group Q] (χ ψ : Q →* Multiplicative (ZMod 2)) : Q →* AddAut A where
  toFun x := t.U h (χ x).toAdd (ψ x).toAdd
  map_one' := by rw [χ.map_one,ψ.map_one]; exact h.U_zero
  map_mul' x y := by rw [χ.map_mul,ψ.map_mul,h.U_mul]; rfl

omit h in
theorem Typ.phi_apply (t : Typ A) (h : t.Core) {Q : Type} [Group Q] (χ ψ : Q →* Multiplicative (ZMod 2)) (x : Q) (a : A) :
    t.phi h χ ψ x a = a + t.zs ((χ x).toAdd*t.ν a + (ψ x).toAdd*t.μ a) := rfl

/-- Die Bedingungen an die Fahne. Im flachen Fall muss χp nichttrivial sein. -/
theorem Typ.Core.tri {Q : Type} [Group Q] (χ ψ : Q →* Multiplicative (ZMod 2)) (hχ : t.tw = true → ∃ x, (χ x).toAdd = 1) :
    Tri (t.phi h χ ψ) t.μ t.ν where
  outer := by obtain ⟨a,h1,_⟩ := h.top; exact ⟨a,by rw [h1]; decide⟩
  inner := by obtain ⟨a,h1,h2⟩ := h.mid; exact ⟨a,h1,by rw [h2]; decide⟩
  act x a := by rw [t.phi_apply,add_sub_cancel_left]; exact h.mzs _
  dbl a := by rw [map_add]; generalize t.ν a = x; revert x; decide
  fix z h1 h2 := by
    obtain ⟨c,rfl⟩ := h.ex_zs h1 h2
    refine ⟨h.zs_self c,fun x => ?_⟩
    rw [t.phi_apply,h1,h2]; simp [t.zs_zero]
  gen l h1 h2 z h3 h4 := by
    have h2 : t.ν l = 1 := (z2 _).resolve_left h2
    rcases h.fix z h3 h4 with e | e
    · exact .inl e
    · right
      cases ht : t.tw
      · left; rw [h.cyc ht l,h2,t.zs_one,e]
      · right
        obtain ⟨x,hx⟩ := hχ ht
        exact ⟨x,by rw [t.phi_apply,add_sub_cancel_left,h1,h2,hx,e,mul_one,mul_zero,add_zero,t.zs_one]⟩

/-! ### Fahnentreue Abbildungen -/

/-- Zwei Moduln: Eine fahnentreue Isomorphie erhält μ, z und ν bis auf ein Vielfaches von μ. -/
theorem flag_form {A' : Type} [AddCommGroup A'] {t' : Typ A'} (h' : t'.Core) (β : A ≃+ A')
    (h1 : ∀ a, t.μ a = 0 ↔ t'.μ (β a) = 0) (h2 : ∀ a, (t.μ a = 0 ∧ t.ν a = 0) ↔ (t'.μ (β a) = 0 ∧ t'.ν (β a) = 0)) :
    β t.z = t'.z ∧ (∀ a, t'.μ (β a) = t.μ a) ∧ ∃ b : ZMod 2, ∀ a, t'.ν (β a) = t.ν a + b*t.μ a := by
  have key (x y : ZMod 2) (hh : x = 0 ↔ y = 0) : y = x := by revert x y; decide
  have hμ (a : A) : t'.μ (β a) = t.μ a := key _ _ (h1 a)
  have hz : β t.z = t'.z := by
    obtain ⟨h3,h4⟩ := (h2 t.z).mp ⟨h.mz,h.nz⟩
    refine (h'.fix _ h3 h4).resolve_left fun e => h.z0 (β.injective (by rw [e,map_zero]))
  refine ⟨hz,hμ,?_⟩
  obtain ⟨n0,n1,n2⟩ := h.top
  have low (a : A) (ha : t.μ a = 0) : t'.ν (β a) = t.ν a := key _ _ (by
    have := h2 a
    rw [hμ a,ha] at this
    simpa using this)
  refine ⟨t'.ν (β n0),fun a => ?_⟩
  rcases z2 (t.μ a) with e | e
  · rw [low a e,e,mul_zero,add_zero]
  · have h3 := low (a - n0) (by rw [map_sub,e,n1,sub_self])
    rw [map_sub,map_sub,map_sub,n2,sub_zero,sub_eq_iff_eq_add] at h3
    rw [h3,e,mul_one]

/-- Fahnentreu, ν- und μ-treu: Wert von U. -/
theorem Typ.Core.isU (β : AddAut A) (h1 : ∀ a, t.μ (β a) = t.μ a) (h2 : ∀ a, t.ν (β a) = t.ν a) : ∃ s u, β = t.U h s u := by
  have d (a : A) : ∃ c, β a = a + t.zs c := by
    obtain ⟨c,hc⟩ := h.ex_zs (a := β a - a) (by rw [map_sub,h1,sub_self]) (by rw [map_sub,h2,sub_self])
    exact ⟨c,by rw [← hc,add_sub_cancel]⟩
  choose c hc using d
  have ca (a b : A) : c (a+b) = c a + c b := by
    apply h.zs_inj
    have := hc (a+b)
    rw [map_add,hc a,hc b] at this
    rw [h.zs_add]
    have h3 : a + b + (t.zs (c a) + t.zs (c b)) = a + b + t.zs (c (a+b)) := by rw [← this]; abel
    exact (add_left_cancel h3).symm
  obtain ⟨n0,n1,n2⟩ := h.top
  obtain ⟨p0,p1,p2⟩ := h.mid
  have hβz : β t.z = t.z := (flag_form h h β (fun a => by rw [h1]) (fun a => by rw [h1,h2])).1
  have cz (e : ZMod 2) : c (t.zs e) = 0 := by
    apply h.zs_inj
    have h3 : β (t.zs e) = t.zs e := by rw [Typ.zs,map_nsmul,hβz]
    have := hc (t.zs e)
    rw [h3,left_eq_add] at this
    rw [this,t.zs_zero]
  refine ⟨c p0,c n0,AddEquiv.ext fun a => ?_⟩
  have c0 : c 0 = 0 := by have := cz 0; rwa [t.zs_zero] at this
  have two : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [hc a,t.U_apply]; congr 2
  have fin (b : A) (e1 : t.μ b = 0) (e2 : t.ν b = 0) : c b = 0 := by
    obtain ⟨e,rfl⟩ := h.ex_zs e1 e2; exact cz e
  rcases z2 (t.μ a) with e1 | e1 <;> rcases z2 (t.ν a) with e2 | e2 <;> rw [e1,e2]
  · rw [fin a e1 e2]; ring
  · have := fin (a+p0) (by rw [map_add,e1,p1,add_zero]) (by rw [map_add,e2,p2]; decide)
    rw [ca] at this
    have h3 : c a = c p0 := by rw [← add_left_inj (c p0),this,two]
    rw [h3]; ring
  · have := fin (a+n0) (by rw [map_add,e1,n1]; decide) (by rw [map_add,e2,n2,add_zero])
    rw [ca] at this
    have h3 : c a = c n0 := by rw [← add_left_inj (c n0),this,two]
    rw [h3]; ring
  · have := fin (a+(n0+p0)) (by rw [map_add,map_add,e1,n1,p1]; decide) (by rw [map_add,map_add,e2,n2,p2]; decide)
    rw [ca,ca] at this
    have h3 : c a = c n0 + c p0 := by rw [← add_left_inj (c n0 + c p0),this,two]
    rw [h3]; ring

/-- Verschiebung von ν kommt im zyklischen Fall nicht vor. -/
theorem Typ.Core.stiff (ht : t.tw = false) (β : AddAut A) (hz : β t.z = t.z) {b : ZMod 2} (h2 : ∀ a, t.ν (β a) = t.ν a + b*t.μ a) : b = 0 := by
  obtain ⟨n0,n1,n2⟩ := h.top
  have h3 := h.cyc ht (β n0)
  rw [h2,n1,n2,← map_add,h.cyc ht n0,n2,t.zs_zero,map_zero,zero_add,mul_one] at h3
  exact h.zs_inj (by rw [t.zs_zero]; exact h3.symm)

end

/-! ### Rechendaten -/

def bz (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Vollständige Daten eines Moduls. -/
structure Typ.Good (t : Typ A) : Prop extends Typ.Core t where
  ok : t.E.Ok
  rm : Reads t.E t.μ t.pm
  rn : Reads t.E t.ν t.pn
  zc : t.z = t.E.pr fun q => if q = 0 then num t.zq else 0
  m0 : FitsOut t.E (AddMonoidHom.id A) (t.mat 0)
  m1 : t.tw = true → ∃ β : AddAut A, (∀ a, t.μ (β a) = t.μ a) ∧ (∀ a, t.ν (β a) = t.ν a + t.μ a) ∧ FitsOut t.E β.toAddMonoidHom (t.mat 1)
  m2 : FitsOut t.E (t.U toCore 1 0).toAddMonoidHom (t.mat 2)
  m3 : FitsOut t.E (t.U toCore 0 1).toAddMonoidHom (t.mat 3)

/-- Wirkungsbausteine zum Label (p,q). -/
def Typ.op (t : Typ A) (h : t.Good) (p q : ℕ) : Op A where
  o k := t.add' h.toCore (bz (p.testBit k)) (bz (q.testBit k))
  sq i j a := by
    change t.zs (_*t.ν (t.zs _) + _*t.μ (t.zs _)) = 0
    rw [(h.toCore.mzs _).1,(h.toCore.mzs _).2,mul_zero,mul_zero,add_zero,t.zs_zero]
  two i a := h.toCore.zs_self _
  four := h.ok.four

/-- Matrix der Wirkung. -/
def Typ.act (t : Typ A) (p q k i j : ℕ) : ℕ :=
  bif Nat.beq j 0 && Bool.xor (p.testBit k && Nat.beq i t.pn) (q.testBit k && Nat.beq i t.pm) then t.zq else 0

theorem unit_pr {E : Md A} (h : E.Ok) (i : ℕ) (hi : i < 3) : E.g i = E.pr fun q => if i = q then 1 else 0 := by
  rw [pr_unit h.four 1 i hi,show (1:ZMod 4).val = 1 from rfl,one_smul]

theorem Typ.act_fits (t : Typ A) (h : t.Good) (p q : ℕ) {N : Act}
    (hN : ∀ k < 4, ∀ i < 3, ∀ j < 3, N k i j = t.act p q k i j) : Fits t.E (t.op h p q) N := by
  intro k hk i hi
  have hm : t.μ (t.E.g i) = bz (Nat.beq i t.pm) := by
    rw [unit_pr h.ok i hi,h.rm.2]
    by_cases e : i = t.pm
    · rw [if_pos e,e,Nat.beq_eq.mpr rfl]; decide
    · have : Nat.beq i t.pm = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact e
      rw [if_neg e,this,map_zero]; rfl
  have hn : t.ν (t.E.g i) = bz (Nat.beq i t.pn) := by
    rw [unit_pr h.ok i hi,h.rn.2]
    by_cases e : i = t.pn
    · rw [if_pos e,e,Nat.beq_eq.mpr rfl]; decide
    · have : Nat.beq i t.pn = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact e
      rw [if_neg e,this,map_zero]; rfl
  change t.zs (_*t.ν _ + _*t.μ _) = _
  rw [hm,hn]
  have e1 : ∀ a b c d : Bool, bz a * bz b + bz c * bz d = bz (Bool.xor (a && b) (c && d)) := by decide
  rw [e1]
  have e2 : (t.E.pr fun j => num (N k i j)) = t.E.pr fun j => num (t.act p q k i j) := by
    simp only [Md.pr]
    exact Finset.sum_congr rfl fun j hj => by rw [hN k hk i hi j (Finset.mem_range.mp hj)]
  rw [e2]
  have n0 : num 0 = 0 := by decide
  cases hb : Bool.xor (p.testBit k && Nat.beq i t.pn) (q.testBit k && Nat.beq i t.pm)
  · change t.zs 0 = _
    simp only [Typ.act,hb,Bool.and_false,cond_false,n0]
    rw [t.zs_zero,pr_zero]
  · change t.zs 1 = _
    rw [t.zs_one,h.zc]
    congr 1; funext j
    simp only [Typ.act,hb,Bool.and_true]
    by_cases e : j = 0
    · subst e; rfl
    · have : Nat.beq j 0 = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact e
      rw [this,if_neg e]; exact n0.symm

end Gruppen2048.Fifth.Sym
