module

public import Gruppen2048.ChainDuoForm

/-! # Karten: Vergleich und Bewegung (d = 4, e = 4) -/

@[expose] public section

namespace Gruppen2048.Chain.Two.Duo

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC
open Gruppen2048.Flat.Mask (Word shear shearGroup Orbits)
open Gruppen2048.Flat.L (X D Lin4 valQ form transv Fix bool field mon)

open scoped commutatorElement

section expand

variable {Q : Type} [Group Q] {A : Q → F} {s : Std Q A} {d : ℕ}

/-- Jede Linearform auf Φ, die t nicht sieht, ist eine Kombination der vier Koordinaten. -/
theorem expand (k : Coords s d 4) {g : Q → F} (hg : ∀ p ∈ series Q 1, ∀ q ∈ series Q 1, g (p*q) = g p + g q) (ht : g s.t = 0) :
    ∃ l0 l1 l2 l3 : F, ∀ q ∈ series Q 1, g q = l0 * k.W 0 q + l1 * k.W 1 q + l2 * k.W 2 q + l3 * k.W 3 q := by
  choose r hr hk hW using fun j : ℕ => k.W_sur fun m => if m = j then 1 else 0
  have pick (u : F) (j : ℕ) : ∃ y ∈ series Q 1, s.k y = 0 ∧ g y = u * g (r j) ∧ ∀ m < 4, k.W m y = u * if m = j then 1 else 0 := by
    rcases scalar_cases u with rfl | rfl
    · exact ⟨1,one_mem _,Std.phi_zero s.k_mul,by rw [Std.phi_zero hg,zero_mul],fun m _ => by rw [Std.phi_zero (k.W_mul m),zero_mul]⟩
    · exact ⟨r j,hr j,hk j,by rw [one_mul],fun m hm => by rw [hW j m hm,one_mul]⟩
  refine ⟨g (r 0),g (r 1),g (r 2),g (r 3),fun q hq => ?_⟩
  obtain ⟨y0,m0,k0,g0,w0⟩ := pick (k.W 0 q) 0
  obtain ⟨y1,m1,k1,g1,w1⟩ := pick (k.W 1 q) 1
  obtain ⟨y2,m2,k2,g2,w2⟩ := pick (k.W 2 q) 2
  obtain ⟨y3,m3,k3,g3,w3⟩ := pick (k.W 3 q) 3
  have tt : ∃ y ∈ series Q 1, s.k y = s.k q ∧ g y = 0 ∧ ∀ m < 4, k.W m y = 0 := by
    rcases scalar_cases (s.k q) with h | h
    · exact ⟨1,one_mem _,by rw [h]; exact Std.phi_zero s.k_mul,Std.phi_zero hg,fun m _ => Std.phi_zero (k.W_mul m)⟩
    · exact ⟨s.t,s.t1,by rw [h,s.k_t],ht,k.W_t⟩
  obtain ⟨y4,m4,k4,g4,w4⟩ := tt
  have n1 := mul_mem m0 m1
  have n2 := mul_mem n1 m2
  have n3 := mul_mem n2 m3
  have e : q = y0*y1*y2*y3*y4 := by
    refine k.ext_phi hq (mul_mem n3 m4) (fun m hm => ?_) ?_
    · rw [k.W_mul m _ n3 _ m4,k.W_mul m _ n2 _ m3,k.W_mul m _ n1 _ m2,k.W_mul m _ m0 _ m1,w0 m hm,w1 m hm,w2 m hm,w3 m hm,w4 m hm]
      have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    · rw [s.k_mul _ n3 _ m4,s.k_mul _ n2 _ m3,s.k_mul _ n1 _ m2,s.k_mul _ m0 _ m1,k0,k1,k2,k3,k4]; ring
  conv_lhs => rw [e]
  rw [hg _ n3 _ m4,hg _ n2 _ m3,hg _ n1 _ m2,hg _ m0 _ m1,g0,g1,g2,g3,g4]
  ring

end expand

/-- Vier Koeffizienten als Zahl unter 16: Bits für V₁, V₂, CA, CB. -/
def code4 (l0 l1 l2 l3 : F) : ℕ := (bool l2).toNat + 2*(bool l3).toNat + 4*(bool l0).toNat + 8*(bool l1).toNat

theorem bcases (P : Bool → Bool → Bool → Bool → Prop) [∀ a b c d, Decidable (P a b c d)] (h : ∀ a b c d, P a b c d) (l0 l1 l2 l3 : F) :
    P (bool l0) (bool l1) (bool l2) (bool l3) := h _ _ _ _

theorem code4_lt (l0 l1 l2 l3 : F) : code4 l0 l1 l2 l3 < 16 := by
  unfold code4; cases bool l0 <;> cases bool l1 <;> cases bool l2 <;> cases bool l3 <;> decide

theorem code4_bits (l0 l1 l2 l3 : F) : (code4 l0 l1 l2 l3).testBit 0 = bool l2 ∧ (code4 l0 l1 l2 l3).testBit 1 = bool l3 ∧
    (code4 l0 l1 l2 l3).testBit 2 = bool l0 ∧ (code4 l0 l1 l2 l3).testBit 3 = bool l1 := by
  unfold code4; cases bool l0 <;> cases bool l1 <;> cases bool l2 <;> cases bool l3 <;> decide

theorem code4_mod (l0 l1 l2 l3 : F) : code4 l0 l1 l2 l3 % 4 = (bool l2).toNat + 2*(bool l3).toNat := by
  unfold code4; cases bool l0 <;> cases bool l1 <;> cases bool l2 <;> cases bool l3 <;> decide

namespace Chart

variable {Q : Type} [Group Q] {A : Q → F} {s s' : Std Q A} {y y' : Typ} {c c' : Bits}

theorem comb_eval (k : Chart s y c) (l0 l1 l2 l3 : F) (q : Q) :
    comb y c (fun i => k.X i q) (code4 l0 l1 l2 l3) = bool (l0 * k.W 0 (q^2) + l1 * k.W 1 (q^2) + l2 * k.W 2 (q^2) + l3 * k.W 3 (q^2)) := by
  obtain ⟨b0,b1,b2,b3⟩ := code4_bits l0 l1 l2 l3
  unfold comb
  rw [b0,b1,b2,b3,← k.h2,← k.h3,← k.hC,k.W0 _ (p1 q),k.W1 _ (p1 q),s.a_sq,s.b_sq,L.bool_add,L.bool_add,L.bool_add,L.bool_mul l0,L.bool_mul l1,
    L.bool_mul l2,L.bool_mul l3]
  change (_ ^^ _ ^^ (_ && bool (s.C q * k.X 0 q)) ^^ (_ && bool (s.C q * k.X 1 q))) = _
  rw [k.X0,k.X1]
  generalize (bool l2 && _) = p1; generalize (bool l3 && _) = p2; generalize (bool l0 && _) = p3; generalize (bool l1 && _) = p4
  cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> rfl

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

theorem orbit_eq (k : Chart s y c) (k' : Chart s' y c') : orbit y c = orbit y c' := by
  have hty := (typ_eq k k').2
  obtain ⟨L,hL⟩ := k.trans k'.toCoords
  have sur (x : X) : ∃ q, (fun i : D => k'.X i q) = x := by
    obtain ⟨q,hq⟩ := k'.X_sur fun i => if h : i < 4 then x ⟨i,h⟩ else 0
    exact ⟨q,funext fun i => by rw [hq i i.isLt,dite_eq_left i.isLt]⟩
  obtain ⟨u0,u1,u2,u3,hU⟩ := expand k.toCoords (k'.W_mul 2) (by rw [← Std.t_eq s s']; exact k'.W_t 2 (by decide))
  obtain ⟨v0,v1',v2',v3,hV⟩ := expand k.toCoords (k'.W_mul 3) (by rw [← Std.t_eq s s']; exact k'.W_t 3 (by decide))
  -- Auf den gemeinsamen Nullstellen von a und b
  have on (g : ℕ → F) (h0 : g 0 = 0) (h1 : g 1 = 0) : ∃ q ∈ series Q 1, k'.W 2 q = g 2 ∧ k'.W 3 q = g 3 ∧ k.W 0 q = 0 ∧ k.W 1 q = 0 := by
    obtain ⟨q,hq,_,h⟩ := k'.W_sur g
    have a0 : s.a q = 0 := by rw [← Std.a_eq s s' hq,← k'.W0 q hq,h 0 (by decide),h0]
    have b0 : s.b q = 0 := by
      have := Std.b_eq s s' hq
      rw [← k'.W1 q hq,h 1 (by decide),h1,a0,mul_zero,add_zero] at this; exact this.symm
    exact ⟨q,hq,h 2 (by decide),h 3 (by decide),by rw [k.W0 q hq,a0],by rw [k.W1 q hq,b0]⟩
  have eqn (g : ℕ → F) (h0 : g 0 = 0) (h1 : g 1 = 0) : ∃ a b : F, g 2 = u2*a+u3*b ∧ g 3 = v2'*a+v3*b := by
    obtain ⟨q,hq,e2,e3,z0,z1⟩ := on g h0 h1
    have h2 := hU q hq; have h3 := hV q hq
    rw [e2,z0,z1] at h2; rw [e3,z0,z1] at h3
    exact ⟨k.W 2 q,k.W 3 q,by rw [h2]; ring,by rw [h3]; ring⟩
  have inv : bool u2 = true ∧ bool v3 = true ∧ bool u3 = false ∨ bool u3 = true ∧ bool v2' = true ∧ bool v3 = false ∨
      (bool u2 = true ∧ bool u3 = true ∧ bool v2' = false ∧ bool v3 = true) ∨ (bool u2 = false ∧ bool u3 = true ∧ bool v2' = true) ∨ (bool u2 = true ∧ bool u3 = true ∧ bool v2' = true ∧ bool v3 = false) := by
    obtain ⟨a,b,h1,h2⟩ := eqn (fun m => if m = 2 then 1 else 0) rfl rfl
    obtain ⟨a',b',h3,h4⟩ := eqn (fun m => if m = 3 then 1 else 0) rfl rfl
    have e1 : (1:F) = u2*a+u3*b := h1
    have e2 : (0:F) = v2'*a+v3*b := h2
    have e3 : (0:F) = u2*a'+u3*b' := h3
    have e4 : (1:F) = v2'*a'+v3*b' := h4
    clear h1 h2 h3 h4 on eqn hU hV
    revert u2 u3 v2' v3 a b a' b'; decide +kernel
  set r := code4 u0 u1 u2 u3 with hr
  set t := code4 v0 v1' v2' v3 with ht
  have mods : r%4 ≠ 0 ∧ t%4 ≠ 0 ∧ r%4 ≠ t%4 := by
    rw [hr,ht,code4_mod,code4_mod]
    revert inv; cases bool u2 <;> cases bool u3 <;> cases bool v2' <;> cases bool v3 <;> decide
  obtain ⟨b,hb1,hb2⟩ := orbit_mix y c r t (code4_lt _ _ _ _) (code4_lt _ _ _ _) mods.1 mods.2.1 mods.2.2
  have main1 (x : X) : v1 c' x = v1 b (L x) := by
    obtain ⟨q,rfl⟩ := sur x
    rw [hL,(hb2 _).1,k.comb_eval,← k'.h2,hU _ (p1 q)]
  have main2 (x : X) : v2 c' x = v2 b (L x) := by
    obtain ⟨q,rfl⟩ := sur x
    rw [hL,(hb2 _).2,k.comb_eval,← k'.h3,hV _ (p1 q)]
  set ε := s'.B s.z with hε
  have L0 (x : X) : L x 0 = x 0 := by
    obtain ⟨q,rfl⟩ := sur x
    rw [hL]; exact (k.X0 q).trans (k'.X0 q).symm
  have L1 (x : X) : L x 1 = x 1 + ε * x 0 := by
    obtain ⟨q,rfl⟩ := sur x
    rw [hL]
    change k.X 1 q = k'.X 1 q + ε * k'.X 0 q
    rw [k.X1,k'.X1,k'.X0,Std.B_eq s s']
    linear_combination (-ε * A q) * (by decide : (2:F) = 0)
  have L2 (hy : y = 2) (x : X) : L x 2 = x 2 := by
    subst hy
    obtain ⟨q,rfl⟩ := sur x
    have h1 := k.hC q; have h2 := k'.hC q
    rw [Std.C_eq s s' q,h1] at h2
    have h3 : k.X 0 q + k.X 2 q = k'.X 0 q + k'.X 2 q := h2
    rw [k.X0,k'.X0] at h3
    rw [hL]; exact add_left_cancel h3
  have rk (y : Typ) (i : D) (h : i.val < y.rank) : i = 0 ∨ i = 1 ∨ (y = 2 ∧ i = 2) := by
    revert y i; decide
  refine hb1.trans ?_
  rcases scalar_cases ε with h0 | h0
  · refine orbit_linear y L (fun i hi x => ?_) b c' main1 main2
    rcases rk y i hi with rfl | rfl | ⟨hy,rfl⟩
    · exact L0 x
    · rw [L1,h0,zero_mul,add_zero]
    · exact L2 hy x
  · have hy : y ≠ 1 := fun h => by rw [hty h] at h0; exact zero_ne_one h0
    let T := transv 1 0 (by decide)
    let b2 := Mask.act 20 (shear2 1 0) b
    have h2 (x : X) := shear_val b (i := 1) (j := 0) (by decide) x
    refine (orbit_flip y hy b b2 (fun x => (h2 x).1) fun x => (h2 x).2).trans ?_
    have tw (x : X) : T (T (L x)) = L x := Flat.L.transv_twice (by decide : (1:D) ≠ 0) (L x)
    refine orbit_linear y (L.trans T) (fun i hi x => ?_) b2 c' (fun x => ?_) fun x => ?_
    · rw [LinearEquiv.trans_apply,Flat.L.transv_apply]
      rcases rk y i hi with rfl | rfl | ⟨hy,rfl⟩
      · rw [L0]; simp
      · rw [L1,L0,h0,ite_eq_left rfl]; linear_combination (x 0) * (by decide : (2:F) = 0)
      · rw [L2 hy]; simp
    · rw [main1,(h2 _).1,LinearEquiv.trans_apply]
      exact congrArg _ (tw x).symm
    · rw [main2,(h2 _).2,LinearEquiv.trans_apply]
      exact congrArg _ (tw x).symm

end Chart

section change

variable {Q : Type} [Group Q] {A : Q → F} {s : Std Q A} {d : ℕ}

/-- W₂ und W₃ durch zwei umkehrbare Kombinationen ersetzen: hier W_i := W_i + uW₀ + vW₁ + wW_j für {i,j} = {2,3}. -/
def addW (k : Coords s d 4) (i j : ℕ) (hi : 2 ≤ i) (hj : j < 4) (hij : i ≠ j) (_h2 : 2 ≤ j) (u v w : F) : Coords s d 4 :=
  { k with
    W := fun m q => k.W m q + if m = i then u * k.W 0 q + v * k.W 1 q + w * k.W j q else 0
    W_mul := fun m p hp q hq => by
      rw [k.W_mul m p hp q hq]
      split
      · rw [k.W_mul 0 p hp q hq,k.W_mul 1 p hp q hq,k.W_mul j p hp q hq]; ring
      · ring
    W_t := fun m hm => by rw [k.W_t m hm,k.W_t 0 (by decide),k.W_t 1 (by decide),k.W_t j hj]; simp
    W_span := fun q hq h hk => by
      have z (m) (hm : m < 4) (h0 : m ≠ i) : k.W m q = 0 := by have := h m hm; rwa [ite_eq_right h0,add_zero] at this
      refine k.W_span q hq (fun m hm => ?_) hk
      by_cases h0 : m = i
      · have := h m hm; rw [ite_eq_left h0,z 0 (by decide) (by omega),z 1 (by decide) (by omega),z j hj (Ne.symm hij)] at this; simpa using this
      · exact z m hm h0
    W_sur := fun v' => by
      obtain ⟨q,h1,h2',h3⟩ := k.W_sur fun m => v' m + if m = i then u * v' 0 + v * v' 1 + w * v' j else 0
      refine ⟨q,h1,h2',fun m hm => ?_⟩
      rw [h3 m hm]
      split
      · rw [h3 0 (by decide),h3 1 (by decide),h3 j hj,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (Ne.symm hij)]
        linear_combination (u * v' 0 + v * v' 1 + w * v' j) * (by decide : (2:F) = 0)
      · ring
    W0 := fun q hq => by rw [ite_eq_right (by omega),add_zero]; exact k.W0 q hq
    W1 := fun q hq => by rw [ite_eq_right (by omega),add_zero]; exact k.W1 q hq }

def flip (k : Coords s d 4) (p : Q) (h0 : A p = 0) (h1 : s.B p = 1) (h2 : s.C p = 0) : Coords (s.flip p h0 h1 h2) d 4 where
  X := fun m q => k.X m q + if m = 1 then k.X 0 q else 0
  W := fun m q => k.W m q + if m = 1 then k.W 0 q else 0
  two := k.two
  two' := k.two'
  X_mul := fun m p q => by rw [k.X_mul m]; split <;> [(rw [k.X_mul 0]; ring); ring]
  X_span := fun q h => by
    have d2 := k.two
    have h0 := h 0 (by omega)
    simp at h0
    refine k.X_span q fun m hm => ?_
    have := h m hm; rw [h0] at this; simpa using this
  X_sur := fun v => by
    have d2 := k.two
    obtain ⟨q,hq⟩ := k.X_sur fun m => v m + if m = 1 then v 0 else 0
    refine ⟨q,fun m hm => ?_⟩
    rw [hq m hm]
    split
    · rw [hq 0 (by omega)]; simp; linear_combination (v 0) * (by decide : (2:F) = 0)
    · ring
  W_mul := fun m p hp q hq => by
    rw [k.W_mul m p hp q hq]
    split
    · rw [k.W_mul 0 p hp q hq]; ring
    · ring
  W_t := fun m hm => by
    change k.W m s.t + (if m = 1 then k.W 0 s.t else 0) = 0
    rw [k.W_t m hm,k.W_t 0 (by decide)]; simp
  W_span := fun q hq h hk => by
    have h0 := h 0 (by decide)
    simp at h0
    refine k.W_span q hq (fun m hm => ?_) hk
    have := h m hm; rw [h0] at this; simpa using this
  W_sur := fun v' => by
    obtain ⟨q,h1,h2,h3⟩ := k.W_sur fun m => v' m + if m = 1 then v' 0 else 0
    refine ⟨q,h1,h2,fun m hm => ?_⟩
    rw [h3 m hm]
    split
    · rw [h3 0 (by decide)]; simp; linear_combination (v' 0) * (by decide : (2:F) = 0)
    · ring
  X0 := fun q => by simpa using k.X0 q
  X1 := fun q => by change k.X 1 q + (if 1 = 1 then k.X 0 q else 0) = s.B q + A q; rw [ite_eq_left rfl,k.X0,k.X1]
  W0 := fun q hq => by change k.W 0 q + (if 0 = 1 then k.W 0 q else 0) = s.a q; rw [ite_eq_right (by decide),add_zero,k.W0 q hq]
  W1 := fun q hq => by change k.W 1 q + (if 1 = 1 then k.W 0 q else 0) = s.b q + s.a q; rw [ite_eq_left rfl,k.W0 q hq,k.W1 q hq]

end change

theorem genes_cases (y : Typ) {g : Word} (hg : g ∈ genes y) : (∃ i j : D, y.rank ≤ i.val ∧ i ≠ j ∧ g = shear2 i j) ∨ (y ≠ 1 ∧ g = shear2 1 0) ∨
    g = shiftA y ∨ g = shiftB y ∨ g = mixA ∨ g = mixB := by
  have h1 : ∀ y : Typ, ∀ w ∈ shearGroup 4 y.rank, ∃ i j : D, y.rank ≤ i.val ∧ i ≠ j ∧ w = shear 4 i.val j.val := by decide +kernel
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,j,h2,h3,rfl⟩ := h1 y w hw
    exact .inl ⟨i,j,h2,h3,rfl⟩
  rcases List.mem_append.mp h with h | h
  · split at h
    · simp at h
    · rename_i hy; exact .inr (.inl ⟨hy,List.mem_singleton.mp h⟩)
  · simp only [mixes,List.mem_cons,List.not_mem_nil,or_false] at h
    exact .inr (.inr h)

namespace Chart

variable {Q : Type} [Group Q] {A : Q → F} {s : Std Q A} {y : Typ} {c : Bits}

theorem move (k : Chart s y c) {g : Word} (hg : g ∈ genes y) : ∃ s' : Std Q A, Nonempty (Chart s' y (Mask.act 20 g c)) := by
  have cf (x x' : X) (h0 : x 0 = x' 0) (h1 : x 1 = x' 1) (h2 : y = 2 → x 2 = x' 2) : cform y x = cform y x' := by
    unfold cform
    split
    · exact h0
    split
    · rw [h0,h1]
    · rename_i a b
      rw [h0,h2 ((by decide : ∀ y : Typ, y ≠ 0 → y ≠ 1 → y = 2) y a b)]
  have sq0 (q : Q) : k.W 0 (q^2) = cform y (fun i => k.X i q) * k.X 0 q := by rw [k.W0 _ (p1 q),s.a_sq,k.hC,← k.X0]
  have sq1 (q : Q) : k.W 1 (q^2) = cform y (fun i => k.X i q) * k.X 1 q := by rw [k.W1 _ (p1 q),s.b_sq,k.hC,← k.X1]
  rcases genes_cases y hg with ⟨i,j,hi,hne,rfl⟩ | ⟨hy,rfl⟩ | rfl | rfl | rfl | rfl
  · have i2 : 2 ≤ i.val := le_trans (by unfold Typ.rank; split <;> decide) hi
    have pt (q : Q) : (fun m : D => k.X m q) = transv i j hne fun m : D => k.X m q + if m.val = i.val then k.X j q else 0 := by
      funext m
      rw [Flat.L.transv_apply]
      by_cases h : i = m
      · subst h; rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_right (fun h => hne (Fin.ext h.symm)),add_zero,add_assoc,dbl,add_zero]
      · rw [ite_eq_right (fun h' => h (Fin.ext h'.symm)),ite_eq_right h,add_zero,add_zero]
    refine ⟨s,⟨{ k.toCoords.shearX i.val j.val i2 j.isLt (fun h => hne (Fin.ext h)) with hC := fun q => ?_, h2 := fun q => ?_, h3 := fun q => ?_ }⟩⟩
    · rw [k.hC]
      have low (m : D) (hm : m ≠ i) : k.X m q = k.X m q + (if m.val = i.val then k.X j q else 0) := by
        rw [ite_eq_right (fun h => hm (Fin.ext h)),add_zero]
      refine cf _ _ (low 0 ?_) (low 1 ?_) fun hy => low 2 ?_
      · rintro rfl; exact absurd i2 (by decide)
      · rintro rfl; exact absurd i2 (by decide)
      · rintro rfl; subst hy; exact absurd hi (by decide)
    · exact ((k.h2 q).trans (congrArg _ (pt q))).trans (shear_val c hne _).1.symm
    · exact ((k.h3 q).trans (congrArg _ (pt q))).trans (shear_val c hne _).2.symm
  · obtain ⟨p,hp⟩ := k.X_sur fun m => if m = 1 then 1 else 0
    have h0 : A p = 0 := by rw [← k.X0,hp 0 (by decide)]; rfl
    have h1 : s.B p = 1 := by rw [← k.X1,hp 1 (by decide)]; rfl
    have h2 : s.C p = 0 := by
      rw [k.hC]
      have x0 : k.X ((0:D):ℕ) p = 0 := hp 0 (by decide)
      have x2 : k.X ((2:D):ℕ) p = 0 := hp 2 (by decide)
      unfold cform; rw [ite_eq_right hy]
      change (if y = 0 then k.X ((0:D):ℕ) p else k.X ((0:D):ℕ) p + k.X ((2:D):ℕ) p) = 0
      rw [x0,x2]; simp
    have pt (q : Q) : (fun m : D => k.X m q) = transv 1 0 (by decide) fun m : D => k.X m q + if m.val = 1 then k.X 0 q else 0 := by
      funext m
      rw [Flat.L.transv_apply]
      change _ = (k.X m q + if m.val = 1 then k.X 0 q else 0) + if 1 = m then (k.X 0 q + 0) else 0
      by_cases h : 1 = m
      · subst h; rw [ite_eq_left (show ((1:D):ℕ) = 1 from rfl),add_zero,add_assoc]; change _ = _ + (k.X 0 q + k.X 0 q); rw [dbl,add_zero]
      · rw [ite_eq_right (fun h' => h (Fin.ext h'.symm)),ite_eq_right h,add_zero,add_zero]
    refine ⟨s.flip p h0 h1 h2,⟨{ flip k.toCoords p h0 h1 h2 with hC := fun q => ?_, h2 := fun q => ?_, h3 := fun q => ?_ }⟩⟩
    · refine (k.hC q).trans ?_
      unfold cform; rw [ite_eq_right hy,ite_eq_right hy]
      change _ = if y = 0 then k.X 0 q + 0 else k.X 0 q + 0 + (k.X 2 q + 0)
      simp
    · change bool (k.W 2 (q^2) + 0) = _
      rw [add_zero]
      exact ((k.h2 q).trans (congrArg _ (pt q))).trans (shear_val c (i := 1) (j := 0) (by decide) _).1.symm
    · change bool (k.W 3 (q^2) + 0) = _
      rw [add_zero]
      exact ((k.h3 q).trans (congrArg _ (pt q))).trans (shear_val c (i := 1) (j := 0) (by decide) _).2.symm
  · refine ⟨s,⟨{ addW k.toCoords 2 3 le_rfl (by decide) (by decide) (by decide) 1 0 0 with hC := k.hC, h2 := fun q => ?_, h3 := fun q => ?_ }⟩⟩
    · refine Eq.trans ?_ (shiftA_val y c _).1.symm
      change bool (k.W 2 (q^2) + (1 * k.W 0 (q^2) + 0 * k.W 1 (q^2) + 0 * k.W 3 (q^2))) = _
      rw [one_mul,zero_mul,zero_mul,add_zero,add_zero,L.bool_add,k.h2,sq0]; rfl
    · refine Eq.trans ?_ (shiftA_val y c _).2.symm
      change bool (k.W 3 (q^2) + 0) = _
      rw [add_zero]; exact k.h3 q
  · refine ⟨s,⟨{ addW k.toCoords 2 3 le_rfl (by decide) (by decide) (by decide) 0 1 0 with hC := k.hC, h2 := fun q => ?_, h3 := fun q => ?_ }⟩⟩
    · refine Eq.trans ?_ (shiftB_val y c _).1.symm
      change bool (k.W 2 (q^2) + (0 * k.W 0 (q^2) + 1 * k.W 1 (q^2) + 0 * k.W 3 (q^2))) = _
      rw [one_mul,zero_mul,zero_mul,add_zero,zero_add,L.bool_add,k.h2,sq1]; rfl
    · refine Eq.trans ?_ (shiftB_val y c _).2.symm
      change bool (k.W 3 (q^2) + 0) = _
      rw [add_zero]; exact k.h3 q
  · refine ⟨s,⟨{ addW k.toCoords 2 3 le_rfl (by decide) (by decide) (by decide) 0 0 1 with hC := k.hC, h2 := fun q => ?_, h3 := fun q => ?_ }⟩⟩
    · refine Eq.trans ?_ (mixA_val c _).1.symm
      change bool (k.W 2 (q^2) + (0 * k.W 0 (q^2) + 0 * k.W 1 (q^2) + 1 * k.W 3 (q^2))) = _
      rw [one_mul,zero_mul,zero_mul,add_zero,zero_add,L.bool_add,k.h2,k.h3]; rfl
    · refine Eq.trans ?_ (mixA_val c _).2.symm
      change bool (k.W 3 (q^2) + 0) = _
      rw [add_zero]; exact k.h3 q
  · refine ⟨s,⟨{ addW k.toCoords 3 2 (by decide) (by decide) (by decide) le_rfl 0 0 1 with hC := k.hC, h2 := fun q => ?_, h3 := fun q => ?_ }⟩⟩
    · refine Eq.trans ?_ (mixB_val c _).1.symm
      change bool (k.W 2 (q^2) + 0) = _
      rw [add_zero]; exact k.h2 q
    · refine Eq.trans ?_ (mixB_val c _).2.symm
      change bool (k.W 3 (q^2) + (0 * k.W 0 (q^2) + 0 * k.W 1 (q^2) + 1 * k.W 2 (q^2))) = _
      rw [one_mul,zero_mul,zero_mul,add_zero,zero_add,L.bool_add,k.h2,k.h3]; rfl

end Chart
end Gruppen2048.Chain.Two.Duo
