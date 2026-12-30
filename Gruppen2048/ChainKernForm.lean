module

public import Gruppen2048.ChainKernLift
public import Gruppen2048.FlatSOrbit

/-! # Karten für d = 5, e = 3

Eine Karte beschreibt (Q,A) durch einen Typ (Lage von C zu A und B) und eine quadratische Form in 15 Bit. Zwei Karten
desselben (Q,A) haben denselben Typ und liegen in derselben Bahn der Scherungen und Verschiebungen. -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC
open Gruppen2048.Flat.Mask (Word shear shearGroup Orbits)
open Gruppen2048.Flat.S (X D Lin5 Bits valQ form transv Fix bool field mon)

open scoped commutatorElement

abbrev Typ := Fin 3

/-- C als Linearform in den Koordinaten. -/
def cform (y : Typ) (x : X) : F := if y = 0 then x 0 else if y = 1 then x 0 + x 1 else x 0 + x 2

structure Chart {Q : Type} [Group Q] {A : Q → F} (s : Std Q A) (y : Typ) (c : Bits) extends Coords s 5 3 where
  hC : ∀ q, s.C q = cform y fun i => X i q
  hc : ∀ q, bool (W 2 (q^2)) = valQ (form c) fun i => X i q

namespace Typ

def rank (y : Typ) : ℕ := if y = 2 then 3 else 2

/-- Verschiebung um CA und CB. -/
def shiftA (y : Typ) : Word := if y = 0 then [(0,15)] else if y = 1 then [(0,15),(1,15)] else [(0,15),(3,15)]
def shiftB (y : Typ) : Word := if y = 0 then [(1,15)] else if y = 1 then [(1,15),(2,15)] else [(1,15),(4,15)]

def genes (y : Typ) : List Word :=
  shearGroup 5 y.rank ++ ((if y = 1 then [] else [shear 5 1 0]) ++ [shiftA y,shiftB y])

abbrev Cell (y : Typ) := Orbits 15 (genes y)

def orbit (y : Typ) (a : Bits) : Cell y := Quot.mk _ a

variable (y : Typ)

theorem same (a : Bits) {g : Word} (h : g ∈ genes y) : orbit y a = orbit y (Mask.act 15 g a) := Quot.sound ⟨g,h,rfl⟩

theorem mem_shear {i j : D} (hi : y.rank ≤ i.val) (hne : i ≠ j) : shear 5 i.val j.val ∈ genes y := by
  have : ∀ y : Typ, ∀ i j : D, y.rank ≤ i.val → i ≠ j → shear 5 i.val j.val ∈ genes y := by decide +kernel
  exact this y i j hi hne

theorem val_shiftA (a : Bits) (x : X) : valQ (form (Mask.act 15 (shiftA y) a)) x = (valQ (form a) x ^^ bool (cform y x * x 0)) := by
  have one (a : Bits) (i : Flat.S.Pos) := S.act_toggle a i x
  have m0 : mon x 0 = bool (x 0) := S.mon₀ x
  have hq (z : F) : z*z = z := by rcases scalar_cases z with rfl | rfl <;> rfl
  have two (a : Bits) (i j : Flat.S.Pos) : valQ (form (Mask.act 15 [(i.val,15),(j.val,15)] a)) x = ((valQ (form a) x ^^ mon x i) ^^ mon x j) := by
    rw [show Mask.act 15 [(i.val,15),(j.val,15)] a = Mask.act 15 [(j.val,15)] (Mask.act 15 [(i.val,15)] a) from rfl,
      S.act_toggle,S.act_toggle]
  fin_cases y
  · exact (one a 0).trans (by rw [m0]; simp [cform,hq])
  · refine (two a 0 1).trans ?_
    rw [m0,S.mon₁]; simp [cform,add_mul,hq,S.bool_add,S.bool_mul,Bool.and_comm]
  · refine (two a 0 3).trans ?_
    rw [m0,show mon x 3 = (bool (x 0) && bool (x 2)) from rfl]; simp [cform,add_mul,hq,S.bool_add,S.bool_mul,Bool.and_comm]

theorem val_shiftB (a : Bits) (x : X) : valQ (form (Mask.act 15 (shiftB y) a)) x = (valQ (form a) x ^^ bool (cform y x * x 1)) := by
  have hq (z : F) : z*z = z := by rcases scalar_cases z with rfl | rfl <;> rfl
  have two (a : Bits) (i j : Flat.S.Pos) : valQ (form (Mask.act 15 [(i.val,15),(j.val,15)] a)) x = ((valQ (form a) x ^^ mon x i) ^^ mon x j) := by
    rw [show Mask.act 15 [(i.val,15),(j.val,15)] a = Mask.act 15 [(j.val,15)] (Mask.act 15 [(i.val,15)] a) from rfl,
      S.act_toggle,S.act_toggle]
  fin_cases y
  · exact (S.act_toggle a 1 x).trans (by rw [S.mon₁]; simp [cform,S.bool_mul])
  · refine (two a 1 2).trans ?_
    rw [S.mon₁,show mon x 2 = (bool (x 1) && bool (x 1)) from rfl]; simp [cform,add_mul,hq,S.bool_add,S.bool_mul]
  · refine (two a 1 4).trans ?_
    rw [S.mon₁,show mon x 4 = (bool (x 1) && bool (x 2)) from rfl]; simp [cform,add_mul,S.bool_add,S.bool_mul,Bool.and_comm]

/-- Verschiebung um uCA + vCB bleibt in der Bahn. -/
theorem orbit_shift (a : Bits) (u v : F) : ∃ b, orbit y a = orbit y b ∧
    ∀ x, valQ (form b) x = (valQ (form a) x ^^ bool (u * (cform y x * x 0) + v * (cform y x * x 1))) := by
  have mA : shiftA y ∈ genes y := by simp [genes]
  have mB : shiftB y ∈ genes y := by simp [genes]
  have s1 : ∃ b, orbit y a = orbit y b ∧ ∀ x, valQ (form b) x = (valQ (form a) x ^^ bool (u * (cform y x * x 0))) := by
    rcases scalar_cases u with rfl | rfl
    · exact ⟨a,rfl,fun x => by rw [zero_mul]; simp [S.bool]⟩
    · exact ⟨_,same y a mA,fun x => by rw [val_shiftA,one_mul]⟩
  obtain ⟨b,h1,h2⟩ := s1
  rcases scalar_cases v with rfl | rfl
  · exact ⟨b,h1,fun x => by rw [h2,zero_mul,add_zero]⟩
  · exact ⟨_,h1.trans (same y b mB),fun x => by rw [val_shiftB,h2,one_mul,S.bool_add,Bool.xor_assoc]⟩

theorem orbit_linear (L : Lin5) (hf : Fix y.rank L) (a b : Bits)
    (h : ∀ x, valQ (form b) x = valQ (form a) (L x)) : orbit y a = orbit y b := by
  let P (M : Lin5) := ∀ u v : Bits, (∀ x, valQ (form v) x = valQ (form u) (M x)) → orbit y u = orbit y v
  suffices P L from this a b h
  apply S.gauss y.rank P _ _ L hf
  · intro u v he
    exact congrArg (orbit y) (S.val_inj v u he).symm
  intro M i j hne hi hp u v he
  have hh := hp u (Mask.act 15 (shear 5 i.val j.val) v) (fun x => by
    rw [S.act_shear _ hne,he]; rfl)
  exact hh.trans (same y v (mem_shear y hi hne)).symm

theorem orbit_flip (hy : y ≠ 1) (a b : Bits) (h : ∀ x, valQ (form b) x = valQ (form a) (transv 1 0 (by decide) x)) :
    orbit y a = orbit y b := by
  have m : shear 5 1 0 ∈ genes y := by rw [genes,ite_eq_right hy]; simp
  have e : Mask.act 15 (shear 5 1 0) a = b := S.val_inj _ _ fun x => by
    rw [h]; exact S.act_shear a (i := 1) (j := 0) (by decide) x
  exact (same y a m).trans (by rw [e])

end Typ

namespace Coords

variable {Q : Type} [Group Q] {A : Q → F} {s : Std Q A} {d e : ℕ} (c : Coords s d e)

theorem ext_phi {p q : Q} (hp : p ∈ series Q 1) (hq : q ∈ series Q 1) (h : ∀ m < e, c.W m p = c.W m q)
    (hk : s.k p = s.k q) : p = q := by
  have hi : q^2 = 1 := s.sq_one q hq
  have h1 : p*q = 1 := c.W_span _ (mul_mem hp hq) (fun m hm => by
    rw [c.W_mul m _ hp _ hq,h m hm]; exact dbl _) (by rw [s.k_mul _ hp _ hq,hk]; exact dbl _)
  rw [sq] at hi
  exact mul_right_cancel (h1.trans hi.symm)

theorem fibre {p q : Q} (h : ∀ i < d, c.X i p = c.X i q) : p⁻¹*q ∈ series Q 1 :=
  c.X_span _ fun i hi => by rw [c.X_mul,Std.hom_inv (c.X_mul i),h i hi]; exact dbl _

/-- Quadrate hängen für Linearformen, die t nicht sehen, nur von den Koordinaten ab. -/
theorem sq_dep {g : Q → F} (hg : ∀ p ∈ series Q 1, ∀ q ∈ series Q 1, g (p*q) = g p + g q) (ht : g s.t = 0) {p q : Q}
    (h : ∀ i < d, c.X i p = c.X i q) : g (p^2) = g (q^2) := by
  have hw := c.fibre h
  have e : q = p * (p⁻¹*q) := (mul_inv_cancel_left p q).symm
  rw [e,s.polar hg ht,s.sq_one _ hw,Std.phi_zero hg,add_zero]
  have h1 : g ⁅p,p⁻¹*q⁆ = 0 := by
    rw [← commutatorElement_inv,s.act _ hw]
    split
    · rw [inv_one]; exact Std.phi_zero hg
    · rw [inv_eq_of_mul_eq_one_left (by rw [← sq]; exact s.sq_one _ s.t1)]; exact ht
  rw [h1,add_zero]

end Coords

theorem fin_ext {f g : ℕ → F} (h : ∀ i : D, f i = g i) : ∀ i < 5, f i = g i := fun i hi => h ⟨i,hi⟩

namespace Chart

variable {Q : Type} [Group Q] {A : Q → F} {s s' : Std Q A} {y y' : Typ} {c c' : Bits}

theorem ne_B (k : Chart s y c) (u v : F) (h : ∀ q, u * A q + v * s.B q = 0) : u = 0 ∧ v = 0 := by
  obtain ⟨p,hp⟩ := k.X_sur fun i => if i = 0 then 1 else 0
  obtain ⟨q,hq⟩ := k.X_sur fun i => if i = 1 then 1 else 0
  have h1 := h p; have h2 := h q
  rw [← k.X0,← k.X1,hp 0 (by decide),hp 1 (by decide)] at h1
  rw [← k.X0,← k.X1,hq 0 (by decide),hq 1 (by decide)] at h2
  simp at h1 h2
  exact ⟨h1,h2⟩

theorem typ_eq (k : Chart s y c) (k' : Chart s' y' c') : y = y' ∧ (y = 1 → s'.B s.z = 0) := by
  have hB := Std.B_eq s s'
  have hh (q : Q) : cform y (fun i => k.X i q) = cform y' (fun i => k'.X i q) := by rw [← k.hC,← k'.hC]; exact (Std.C_eq s s' q).symm
  set ε := s'.B s.z
  have x0 (q) : k.X 0 q = A q := k.X0 q
  have x1 (q) : k.X 1 q = s.B q := k.X1 q
  have x0' (q) : k'.X 0 q = A q := k'.X0 q
  have x1' (q) : k'.X 1 q = s.B q + ε * A q := (k'.X1 q).trans (hB q)
  have key : ∀ y y' : Typ, (∀ q, cform y (fun i => k.X i q) = cform y' (fun i => k'.X i q)) → y = y' ∧ (y = 1 → ε = 0) := by
    intro y y' hh
    obtain ⟨p,hp⟩ := k.X_sur fun i => if i = 2 then 1 else 0
    obtain ⟨p',hp'⟩ := k'.X_sur fun i => if i = 2 then 1 else 0
    have p0 : A p = 0 := by rw [← x0,hp 0 (by decide)]; rfl
    have p1 : s.B p = 0 := by rw [← x1,hp 1 (by decide)]; rfl
    have p0' : A p' = 0 := by rw [← x0',hp' 0 (by decide)]; rfl
    have p1' : s.B p' = 0 := by
      have := x1' p'; rw [hp' 1 (by decide),p0',mul_zero,add_zero] at this; exact this.symm
    have p2 := hp 2 (by decide); have p2' := hp' 2 (by decide)
    have q2 := hh p; have q2' := hh p'
    fin_cases y <;> fin_cases y' <;> simp [cform,x0,x1,x0',x1',p0,p1,p0',p1',p2,p2'] at q2 q2' hh ⊢
    · have := k.ne_B ε 1 (fun q => by have := hh q; linear_combination this)
      exact one_ne_zero this.2
    · have := k.ne_B 0 1 (fun q => by have := hh q; linear_combination this)
      exact one_ne_zero this.2
    · exact (k.ne_B ε 0 (fun q => by have := hh q; simp_all)).1
  exact key y y' hh

end Chart
end Gruppen2048.Chain.Two
