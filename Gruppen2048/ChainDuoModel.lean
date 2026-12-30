module

public import Gruppen2048.ChainDuoCell

/-! # Die Gruppe Q(y,c) zu Typ und Form -/

@[expose] public section

namespace Gruppen2048.Chain.Two.Duo

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC
open Gruppen2048.Flat.L (X D valQ form field mon Pos bool)

open scoped commutatorElement

/-- Bilineare Form mit Diagonale c. -/
def bil (c : Flat.L.Bits) (x x' : X) : F := ∑ k : Pos, Flat.L.weight c k * (x (Flat.L.pair k).val.1 * x' (Flat.L.pair k).val.2)

theorem bil_left (c : Flat.L.Bits) (x x' z : X) : bil c (x+x') z = bil c x z + bil c x' z := by
  unfold bil; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.add_apply]; ring

theorem bil_right (c : Flat.L.Bits) (x z z' : X) : bil c x (z+z') = bil c x z + bil c x z' := by
  unfold bil; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.add_apply]; ring

theorem bil_zero (c : Flat.L.Bits) (x : X) : bil c 0 x = 0 := by
  unfold bil; exact Finset.sum_eq_zero fun k _ => by rw [Pi.zero_apply]; ring

theorem bil_zero' (c : Flat.L.Bits) (x : X) : bil c x 0 = 0 := by
  unfold bil; exact Finset.sum_eq_zero fun k _ => by rw [Pi.zero_apply]; ring

theorem bil_diag (c : Flat.L.Bits) (x : X) : Flat.L.bool (bil c x x) = valQ (form c) x := by
  rw [Flat.L.val_dot]; refine congrArg Flat.L.bool (Finset.sum_congr rfl fun k _ => congrArg (fun t => Flat.L.weight c k * t) ?_)
  unfold mon; rw [← Flat.L.bool_mul,Flat.L.to_field]

theorem cform_add (y : Typ) (x z : X) : cform y (x+z) = cform y x + cform y z := by
  unfold cform; split
  · rfl
  split <;> (simp only [Pi.add_apply]; ring)

theorem cform_zero (y : Typ) : cform y 0 = 0 := by unfold cform; simp

@[ext] structure Mod (y : Typ) (c : Bits) where
  x : X
  w0 : F
  w1 : F
  w2 : F
  w3 : F
  t : F

namespace Mod

variable {y : Typ} {c : Bits}

theorem two0 : (2:F) = 0 := by decide

instance : Mul (Mod y c) := ⟨fun p q => ⟨p.x+q.x,p.w0+q.w0+cform y p.x*q.x 0,p.w1+q.w1+cform y p.x*q.x 1,p.w2+q.w2+bil (lo c) p.x q.x,p.w3+q.w3+bil (Duo.hi c) p.x q.x,
  p.t+q.t+p.w0*q.x 1+p.w1*q.x 0+cform y p.x*q.x 0*q.x 1⟩⟩
instance : One (Mod y c) := ⟨⟨0,0,0,0,0,0⟩⟩
instance : Inv (Mod y c) := ⟨fun p => ⟨p.x,p.w0+cform y p.x*p.x 0,p.w1+cform y p.x*p.x 1,p.w2+bil (lo c) p.x p.x,p.w3+bil (Duo.hi c) p.x p.x,
  p.t+p.w0*p.x 1+p.w1*p.x 0+cform y p.x*p.x 0*p.x 1⟩⟩

theorem mx (p q : Mod y c) : (p*q).x = p.x+q.x := rfl
theorem m0 (p q : Mod y c) : (p*q).w0 = p.w0+q.w0+cform y p.x*q.x 0 := rfl
theorem m1 (p q : Mod y c) : (p*q).w1 = p.w1+q.w1+cform y p.x*q.x 1 := rfl
theorem m2 (p q : Mod y c) : (p*q).w2 = p.w2+q.w2+bil (lo c) p.x q.x := rfl
theorem m3 (p q : Mod y c) : (p*q).w3 = p.w3+q.w3+bil (Duo.hi c) p.x q.x := rfl
theorem mt (p q : Mod y c) : (p*q).t = p.t+q.t+p.w0*q.x 1+p.w1*q.x 0+cform y p.x*q.x 0*q.x 1 := rfl
theorem ox : (1 : Mod y c).x = 0 := rfl
theorem o0 : (1 : Mod y c).w0 = 0 := rfl
theorem o1 : (1 : Mod y c).w1 = 0 := rfl
theorem o2 : (1 : Mod y c).w2 = 0 := rfl
theorem o3 : (1 : Mod y c).w3 = 0 := rfl
theorem ot : (1 : Mod y c).t = 0 := rfl

theorem dblX (x : X) : x + x = 0 := funext fun _ => dbl _

instance : Group (Mod y c) := Group.ofLeftAxioms
  (fun p q r => by
    refine Mod.ext (add_assoc _ _ _) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [mx,m0,m1,m2,m3,mt,cform_add,bil_left,bil_right,Pi.add_apply] <;> ring)
  (fun p => by
    refine Mod.ext (zero_add _) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [ox,o0,o1,o2,o3,ot,m0,m1,m2,m3,mt,cform_zero,bil_zero] <;> ring)
  (fun p => by
    refine Mod.ext (dblX _) ?_ ?_ ?_ ?_ ?_
    · change p.w0+cform y p.x*p.x 0+p.w0+cform y p.x*p.x 0 = 0
      linear_combination (p.w0+cform y p.x*p.x 0)*two0
    · change p.w1+cform y p.x*p.x 1+p.w1+cform y p.x*p.x 1 = 0
      linear_combination (p.w1+cform y p.x*p.x 1)*two0
    · change p.w2+bil (lo c) p.x p.x+p.w2+bil (lo c) p.x p.x = 0
      linear_combination (p.w2+bil (lo c) p.x p.x)*two0
    · change p.w3+bil (Duo.hi c) p.x p.x+p.w3+bil (Duo.hi c) p.x p.x = 0
      linear_combination (p.w3+bil (Duo.hi c) p.x p.x)*two0
    · change p.t+p.w0*p.x 1+p.w1*p.x 0+cform y p.x*p.x 0*p.x 1+p.t+(p.w0+cform y p.x*p.x 0)*p.x 1+(p.w1+cform y p.x*p.x 1)*p.x 0+
        cform y p.x*p.x 0*p.x 1 = 0
      linear_combination (p.t+p.w0*p.x 1+p.w1*p.x 0+2*cform y p.x*p.x 0*p.x 1)*two0)

def equiv : Mod y c ≃ X × F × F × F × F × F where
  toFun p := (p.x,p.w0,p.w1,p.w2,p.w3,p.t)
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite (Mod y c) := Finite.of_equiv _ equiv.symm

theorem card : Nat.card (Mod y c) = 2^9 := by
  rw [Nat.card_congr equiv]; simp [Nat.card_prod,X,D,F,Vec]

/-- Das zentrale Element. -/
def T (s : F) : Mod y c := ⟨0,0,0,0,0,s⟩

theorem T_mul (s : F) (p : Mod y c) : T s * p = ⟨p.x,p.w0,p.w1,p.w2,p.w3,p.t+s⟩ := by
  refine Mod.ext (zero_add _) ?_ ?_ ?_ ?_ ?_ <;> simp only [m0,m1,m2,m3,mt,T,cform_zero,bil_zero] <;> ring

theorem mul_T (s : F) (p : Mod y c) : p * T s = ⟨p.x,p.w0,p.w1,p.w2,p.w3,p.t+s⟩ := by
  refine Mod.ext (add_zero _) ?_ ?_ ?_ ?_ ?_ <;> simp only [m0,m1,m2,m3,mt,T,bil_zero',Pi.zero_apply] <;> ring

theorem T_zero : (T 0 : Mod y c) = 1 := rfl

theorem act {w : Mod y c} (hw : w.x = 0) (p : Mod y c) : ⁅w,p⁆ = T (w.w0*p.x 1+w.w1*p.x 0) := by
  have h : w*p = T (w.w0*p.x 1+w.w1*p.x 0) * (p*w) := by
    rw [T_mul]
    refine Mod.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [mx,m0,m1,m2,m3,mt,hw,cform_zero,bil_zero,bil_zero',Pi.zero_apply]
    · rw [zero_add,add_zero]
    all_goals ring
  rw [commutatorElement_def,h]; group

theorem sq_x (p : Mod y c) : (p^2).x = 0 := by rw [sq,mx,dblX]
theorem sq_0 (p : Mod y c) : (p^2).w0 = cform y p.x*p.x 0 := by rw [sq,m0,dbl,zero_add]
theorem sq_1 (p : Mod y c) : (p^2).w1 = cform y p.x*p.x 1 := by rw [sq,m1,dbl,zero_add]
theorem sq_2 (p : Mod y c) : (p^2).w2 = bil (lo c) p.x p.x := by rw [sq,m2,dbl,zero_add]
theorem sq_3 (p : Mod y c) : (p^2).w3 = bil (Duo.hi c) p.x p.x := by rw [sq,m3,dbl,zero_add]
theorem sq_t (p : Mod y c) : (p^2).t = p.w0*p.x 1+p.w1*p.x 0+cform y p.x*p.x 0*p.x 1 := by rw [sq,mt,dbl,zero_add]

theorem sq_phi {w : Mod y c} (hw : w.x = 0) : w^2 = 1 := by
  refine Mod.ext (sq_x w) ?_ ?_ ?_ ?_ ?_
  · rw [sq_0,hw,cform_zero,zero_mul]; rfl
  · rw [sq_1,hw,cform_zero,zero_mul]; rfl
  · rw [sq_2,hw,bil_zero]; rfl
  · rw [sq_3,hw,bil_zero]; rfl
  · rw [sq_t,hw,cform_zero,Pi.zero_apply,Pi.zero_apply]; change _ = (0:F); ring

/-! ### Die Reihe -/

def sumBit (T : ℕ) (l : List ℕ) : Bool := l.foldr (fun n b => T.testBit n ^^ b) false

/-- Zeugen dafür, dass CA, CB und die Form unabhängig sind. -/
def spanOK (y : Typ) (c : ℕ) (ls : List (List ℕ)) : Bool :=
  (List.range 4).all fun m => (ls.getD m []).all (· < 16) && sumBit (tabCA y) (ls.getD m []) == (m == 0) &&
    sumBit (tabCB y) (ls.getD m []) == (m == 1) && sumBit (tabV1 c) (ls.getD m []) == (m == 2) && sumBit (tabV2 c) (ls.getD m []) == (m == 3)

theorem x_zero {w : Mod y c} (hw : w ∈ series (Mod y c) 1) : w.x = 0 :=
  funext fun i => Std.hom_zero (g := fun p : Mod y c => p.x i) (fun _ _ => rfl) hw

theorem reach (l : List ℕ) (hl : ∀ n ∈ l, n < 16) : ∃ g ∈ series (Mod y c) 1, Flat.L.bool g.w0 = sumBit (tabCA y) l ∧
    Flat.L.bool g.w1 = sumBit (tabCB y) l ∧ bool g.w2 = sumBit (tabV1 c) l ∧ bool g.w3 = sumBit (tabV2 c) l := by
  induction l with
  | nil => exact ⟨1,one_mem _,by simp [o0,sumBit,Flat.L.bool],by simp [o1,sumBit,Flat.L.bool],by simp [o2,sumBit,Flat.L.bool],by simp [o3,sumBit,Flat.L.bool]⟩
  | cons n l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨g,h1,h2,h3,h4,h5⟩ := ih hl.2
    let p : Mod y c := ⟨vec n,0,0,0,0,0⟩
    refine ⟨p^2*g,mul_mem (p1 p) h1,?_,?_,?_,?_⟩
    · rw [m0,sq_x,cform_zero,zero_mul,add_zero,Flat.L.bool_add,h2,sq_0]
      refine congrArg (· ^^ _) ?_
      rw [tabCA,num_bit,decide_eq_true hl.1]; rfl
    · rw [m1,sq_x,cform_zero,zero_mul,add_zero,Flat.L.bool_add,h3,sq_1]
      refine congrArg (· ^^ _) ?_
      rw [tabCB,num_bit,decide_eq_true hl.1]; rfl
    · rw [m2,sq_x,bil_zero,add_zero,Flat.L.bool_add,h4,sq_2]
      have e : bool (bil (lo c) p.x p.x) = (tabV1 c).testBit n := (bil_diag _ (vec n)).trans (tabV1_bit c n hl.1).symm
      rw [e]; rfl
    · rw [m3,sq_x,bil_zero,add_zero,Flat.L.bool_add,h5,sq_3]
      have e : bool (bil (Duo.hi c) p.x p.x) = (tabV2 c).testBit n := (bil_diag _ (vec n)).trans (tabV2_bit c n hl.1).symm
      rw [e]; rfl

variable {ls : List (List ℕ)} (hs : spanOK y c ls = true)

theorem bz {x : F} {b : Bool} (h : Flat.L.bool x = b) : x = if b then 1 else 0 := by rw [← h]; exact (Flat.L.to_field x).symm

include hs in
theorem unitsW (m : ℕ) (hm : m < 4) : ∃ g ∈ series (Mod y c) 1, g.w0 = (if m = 0 then 1 else 0) ∧ g.w1 = (if m = 1 then 1 else 0) ∧
    g.w2 = (if m = 2 then 1 else 0) ∧ g.w3 = if m = 3 then 1 else 0 := by
  simp only [spanOK,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := hs m hm
  obtain ⟨g,g1,g2,g3,g4,g5⟩ := reach (y := y) (c := c) _ h1
  have k (j : ℕ) {x : F} {b : Bool} (e1 : Flat.L.bool x = b) (e2 : b = (m == j)) : x = if m = j then 1 else 0 := by
    rw [bz (e1.trans e2)]
    by_cases h : m = j
    · rw [ite_eq_left h,ite_eq_left (beq_iff_eq.mpr h)]
    · rw [ite_eq_right h,ite_eq_right (fun e => h (beq_iff_eq.mp e))]
  exact ⟨g,g1,k 0 g2 h2,k 1 g3 h3,k 2 g4 h4,k 3 g5 h5⟩

include hs in
theorem T_one : (T 1 : Mod y c) ∈ series (Mod y c) 2 := by
  obtain ⟨g,h1,h2,h3,_⟩ := unitsW hs 0 (by decide)
  have := br_mem h1 (⟨ei 1,0,0,0,0,0⟩ : Mod y c)
  rw [act (x_zero h1),h2,h3] at this
  exact this

include hs in
theorem phi_iff (w : Mod y c) : w ∈ series (Mod y c) 1 ↔ w.x = 0 := by
  refine ⟨x_zero,fun hw => ?_⟩
  obtain ⟨g0,h0,a0,b0,c0,d0⟩ := unitsW hs 0 (by decide)
  obtain ⟨g1,h1,a1,b1,c1,d1⟩ := unitsW hs 1 (by decide)
  obtain ⟨g2,h2,a2,b2,c2,d2⟩ := unitsW hs 2 (by decide)
  obtain ⟨g3,h3,a3,b3,c3,d3⟩ := unitsW hs 3 (by decide)
  have pick (s : F) (g : Mod y c) (hg : g ∈ series (Mod y c) 1) : ∃ g' ∈ series (Mod y c) 1, g'.w0 = s*g.w0 ∧ g'.w1 = s*g.w1 ∧ g'.w2 = s*g.w2 ∧ g'.w3 = s*g.w3 := by
    rcases scalar_cases s with rfl | rfl
    · exact ⟨1,one_mem _,by rw [o0,zero_mul],by rw [o1,zero_mul],by rw [o2,zero_mul],by rw [o3,zero_mul]⟩
    · exact ⟨g,hg,by rw [one_mul],by rw [one_mul],by rw [one_mul],by rw [one_mul]⟩
  obtain ⟨k0,m0',p0,q0,r0,s0⟩ := pick w.w0 g0 h0
  obtain ⟨k1,m1',p1',q1,r1,s1⟩ := pick w.w1 g1 h1
  obtain ⟨k2,m2',p2,q2,r2,s2⟩ := pick w.w2 g2 h2
  obtain ⟨k3,m3',p3,q3,r3,s3⟩ := pick w.w3 g3 h3
  let g := k0*k1*k2*k3
  have hg : g ∈ series (Mod y c) 1 := mul_mem (mul_mem (mul_mem m0' m1') m2') m3'
  have e : w = T (w.t + g.t) * g := by
    rw [T_mul]
    refine Mod.ext (hw.trans (x_zero hg).symm) ?_ ?_ ?_ ?_ ?_
    · change w.w0 = (k0*k1*k2*k3).w0
      rw [m0,m0,m0,x_zero m0',x_zero (mul_mem m0' m1'),x_zero (mul_mem (mul_mem m0' m1') m2'),p0,p1',p2,p3,a0,a1,a2,a3]; simp [cform_zero]
    · change w.w1 = (k0*k1*k2*k3).w1
      rw [m1,m1,m1,x_zero m0',x_zero (mul_mem m0' m1'),x_zero (mul_mem (mul_mem m0' m1') m2'),q0,q1,q2,q3,b0,b1,b2,b3]; simp [cform_zero]
    · change w.w2 = (k0*k1*k2*k3).w2
      rw [m2,m2,m2,x_zero m0',x_zero (mul_mem m0' m1'),x_zero (mul_mem (mul_mem m0' m1') m2'),r0,r1,r2,r3,c0,c1,c2,c3]; simp [bil_zero]
    · change w.w3 = (k0*k1*k2*k3).w3
      rw [m3,m3,m3,x_zero m0',x_zero (mul_mem m0' m1'),x_zero (mul_mem (mul_mem m0' m1') m2'),s0,s1,s2,s3,d0,d1,d2,d3]; simp [bil_zero]
    · change w.t = g.t + (w.t+g.t); linear_combination (-g.t)*two0
  rw [e]
  refine mul_mem ?_ hg
  rcases scalar_cases (w.t+g.t) with h | h
  · rw [h]; exact one_mem _
  · rw [h]; exact series_antitone (by decide) (T_one hs)

/-- Untergruppe der T s. -/
def zen : Subgroup (Mod y c) where
  carrier := {p | ∃ s, p = T s}
  one_mem' := ⟨0,rfl⟩
  mul_mem' := by rintro _ _ ⟨s,rfl⟩ ⟨s',rfl⟩; exact ⟨s+s',by rw [T_mul]; exact Mod.ext rfl rfl rfl rfl rfl (add_comm _ _)⟩
  inv_mem' := by
    rintro _ ⟨s,rfl⟩
    refine ⟨s,inv_eq_of_mul_eq_one_left ?_⟩
    rw [T_mul]; exact Mod.ext rfl rfl rfl rfl rfl (dbl s)

include hs in
theorem two_eq : series (Mod y c) 2 = zen := by
  refine le_antisymm ?_ ?_
  · rw [series_succ]
    refine sup_le ((Subgroup.closure_le _).mpr ?_) (Subgroup.commutator_le.mpr fun x hx y _ => ?_)
    · rintro _ ⟨x,hx,rfl⟩
      change x^2 ∈ zen
      rw [sq_phi (x_zero hx)]; exact one_mem _
    · rw [act (x_zero hx)]; exact ⟨_,rfl⟩
  · rintro _ ⟨s,rfl⟩
    rcases scalar_cases s with rfl | rfl
    · exact one_mem _
    · exact T_one hs

include hs in
theorem three_eq : series (Mod y c) 3 = ⊥ := by
  rw [eq_bot_iff,series_succ,two_eq hs]
  refine sup_le ((Subgroup.closure_le _).mpr ?_) (Subgroup.commutator_le.mpr fun x hx y _ => ?_)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨s,rfl⟩ := hx
    exact sq_phi rfl
  · obtain ⟨s,rfl⟩ := hx
    rw [act rfl]
    change T (0*_+0*_) ∈ _
    rw [zero_mul,zero_mul,add_zero]; exact rfl

def phiEquiv : {p : Mod y c // p.x = 0} ≃ F × F × F × F × F where
  toFun p := (p.val.w0,p.val.w1,p.val.w2,p.val.w3,p.val.t)
  invFun p := ⟨⟨0,p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩,rfl⟩
  left_inv p := Subtype.ext (Mod.ext p.property.symm rfl rfl rfl rfl rfl)
  right_inv _ := rfl

noncomputable def zenEquiv : (zen : Subgroup (Mod y c)) ≃ F := (Equiv.ofBijective (fun s : F => (⟨T s,s,rfl⟩ : (zen : Subgroup (Mod y c))))
  ⟨fun _ _ h => congrArg (fun p => Mod.t p.val) h,fun ⟨_,s,h⟩ => ⟨s,Subtype.ext h.symm⟩⟩).symm

include hs in
theorem shape : HasShape (Mod y c) (4::4::List.replicate 1 1) := by
  intro i
  match i with
  | 0 => rw [series_zero,Subgroup.card_top,card]; rfl
  | 1 =>
    have e : (series (Mod y c) 1) ≃ {p : Mod y c // p.x = 0} := Equiv.subtypeEquivRight (phi_iff hs)
    rw [Nat.card_congr e,Nat.card_congr phiEquiv]; simp [Nat.card_prod,F]
  | 2 => rw [two_eq hs,Nat.card_congr zenEquiv]; simp [F]
  | i+3 =>
    rw [series_stays (by omega : 3 ≤ i+3) (three_eq hs)]; simp

include hs in
theorem skip : Skip (Mod y c) 2 := by
  intro x hx
  rw [two_eq hs] at hx
  obtain ⟨s,rfl⟩ := hx
  rw [sq_phi rfl]; exact one_mem _

/-- Der Charakter A. -/
def base : Base (Mod y c) := ⟨fun p => p.x 0,fun _ _ => rfl,⟨⟨ei 0,0,0,0,0,0⟩,rfl⟩⟩

noncomputable def std (hs : spanOK y c ls = true) : Std (Mod y c) (base (y := y) (c := c)).c where
  t := T 1
  z := ⟨ei 0,0,0,0,0,0⟩
  B p := p.x 1
  C p := cform y p.x
  a p := p.w0
  b p := p.w1
  k p := p.t
  t_mem := T_one hs
  t_all x hx := by
    rw [two_eq hs] at hx
    obtain ⟨s,rfl⟩ := hx
    rcases scalar_cases s with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  t_comm x := by rw [mul_T,T_mul]
  A_mul _ _ := rfl
  B_mul _ _ := rfl
  C_mul _ _ := cform_add y _ _
  a_mul x hx z _ := by rw [m0,x_zero hx,cform_zero,zero_mul,add_zero]
  b_mul x hx z _ := by rw [m1,x_zero hx,cform_zero,zero_mul,add_zero]
  k_mul x hx z hz := by rw [mt,x_zero hx,x_zero hz,cform_zero,Pi.zero_apply,Pi.zero_apply]; ring
  A_z := rfl
  B_z := rfl
  C_z := by rw [cform_ei]; simp [cbit]
  a_t := rfl
  b_t := rfl
  k_t := rfl
  a_sq := sq_0
  b_sq := sq_1
  k_sq x h1 h2 := by
    have h1 : x.x 0 = 0 := h1
    rw [sq_t,h1,h2]; ring
  sq_one w hw := sq_phi (x_zero hw)
  comm w hw x hx := by
    have := act (x_zero hw) x
    rw [x_zero hx,Pi.zero_apply,Pi.zero_apply,mul_zero,mul_zero,add_zero,T_zero] at this
    exact commutatorElement_eq_one_iff_mul_comm.mp this
  act w hw x := by
    rw [act (x_zero hw)]
    change T (w.w0*x.x 1+w.w1*x.x 0) = if w.w0*x.x 1+w.w1*x.x 0 = 0 then 1 else T 1
    split
    · rename_i h; rw [h]; rfl
    · rename_i h; rw [(scalar_cases _).resolve_left h]
  B_out := ⟨⟨ei 1,0,0,0,0,0⟩,rfl,rfl⟩

noncomputable def chart (hs : spanOK y c ls = true) : Chart (std hs) y c where
  X i p := if h : i < 4 then p.x ⟨i,h⟩ else 0
  W m p := if m = 0 then p.w0 else if m = 1 then p.w1 else if m = 2 then p.w2 else p.w3
  two := by decide
  two' := by decide
  X_mul i p q := by
    split
    · rfl
    · rw [add_zero]
  X_span q h := (phi_iff hs q).mpr (funext fun i => by have := h i i.isLt; rwa [dite_eq_left i.isLt] at this)
  X_sur v := ⟨⟨fun i => v i,0,0,0,0,0⟩,fun i hi => by rw [dite_eq_left hi]⟩
  W_mul m p hp q _ := by
    split
    · rw [m0,x_zero hp,cform_zero,zero_mul,add_zero]
    split
    · rw [m1,x_zero hp,cform_zero,zero_mul,add_zero]
    split
    · rw [m2,x_zero hp,bil_zero,add_zero]
    · rw [m3,x_zero hp,bil_zero,add_zero]
  W_t m _ := by
    split
    · rfl
    split
    · rfl
    split <;> rfl
  W_span q hq h hk := by
    refine Mod.ext (x_zero hq) ?_ ?_ ?_ ?_ hk
    · exact h 0 (by decide)
    · exact h 1 (by decide)
    · exact h 2 (by decide)
    · exact h 3 (by decide)
  W_sur v := by
    refine ⟨⟨0,v 0,v 1,v 2,v 3,0⟩,(phi_iff hs _).mpr rfl,rfl,fun m hm => ?_⟩
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  X0 _ := rfl
  X1 _ := rfl
  W0 _ _ := rfl
  W1 _ _ := rfl
  hC _ := rfl
  h2 q := (congrArg bool (sq_2 q)).trans (bil_diag (lo c) q.x)
  h3 q := (congrArg bool (sq_3 q)).trans (bil_diag (Duo.hi c) q.x)

end Mod
end Gruppen2048.Chain.Two.Duo
