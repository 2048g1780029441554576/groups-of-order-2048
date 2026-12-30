module

public import Gruppen2048.ChainKernForm
public import Gruppen2048.ChainKernExist

/-! # Karten: Vergleich, Bewegung, Existenz (d = 5, e = 3) -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC
open Gruppen2048.Flat.Mask (Word shear shearGroup Orbits)
open Gruppen2048.Flat.S (X D Lin5 Bits valQ form transv Fix bool field mon)

namespace Coords

variable {Q : Type} [Group Q] {A : Q → F} {s s' : Std Q A} {d e : ℕ}

theorem trans_dep (k : Coords s d e) (k' : Coords s' d e) {p q : Q} (h : ∀ i < d, k'.X i p = k'.X i q) (i : ℕ) :
    k.X i p = k.X i q := by
  have h1 := Std.hom_zero (k.X_mul i) (k'.fibre h)
  rw [k.X_mul,Std.hom_inv (k.X_mul i)] at h1; exact CharTwo.add_eq_zero.mp h1

/-- Der Übergang zwischen zwei Koordinatensätzen auf Q/Φ. -/
theorem trans (k : Coords s d e) (k' : Coords s' d e) : ∃ L : (Fin d → F) ≃ₗ[F] (Fin d → F),
    ∀ q, L (fun i : Fin d => k'.X i q) = fun i : Fin d => k.X i q := by
  have ex {t : Std Q A} (k : Coords t d e) (x : Fin d → F) : ∃ q, ∀ i : Fin d, k.X i q = x i := by
    obtain ⟨q,hq⟩ := k.X_sur fun i => if h : i < d then x ⟨i,h⟩ else 0
    exact ⟨q,fun i => by rw [hq i i.isLt,dite_eq_left i.isLt]⟩
  choose σ hσ using ex k
  choose τ hτ using ex k'
  have lt {f g : ℕ → F} (h : ∀ i : Fin d, f i = g i) : ∀ i < d, f i = g i := fun i hi => h ⟨i,hi⟩
  have h1 (q) (i : ℕ) : k.X i (τ fun i => k'.X i q) = k.X i q := trans_dep k k' (lt fun i => hτ _ i) i
  have h2 (q) (i : ℕ) : k'.X i (σ fun i => k.X i q) = k'.X i q := trans_dep k' k (lt fun i => hσ _ i) i
  let f : (Fin d → F) ≃+ (Fin d → F) := {
    toFun := fun x i => k.X i (τ x)
    invFun := fun x i => k'.X i (σ x)
    left_inv := fun x => by funext i; exact (h2 (τ x) i).trans (hτ x i)
    right_inv := fun x => by funext i; exact (h1 (σ x) i).trans (hσ x i)
    map_add' := fun x y => by
      funext i
      change k.X i (τ (x+y)) = k.X i (τ x) + k.X i (τ y)
      rw [← k.X_mul]
      exact trans_dep k k' (lt fun i => by rw [hτ,k'.X_mul,hτ,hτ]; rfl) i }
  refine ⟨{ f with map_smul' := fun r x => ?_ },fun q => funext fun i => h1 q i⟩
  rcases scalar_cases r with rfl | rfl
  · rw [zero_smul,RingHom.id_apply,zero_smul]; exact map_zero f
  · rw [one_smul,RingHom.id_apply,one_smul]

/-- Jede Linearform auf Φ, die t nicht sieht, ist eine Kombination der Koordinaten. -/
theorem expand (k : Coords s d 3) {g : Q → F} (hg : ∀ p ∈ series Q 1, ∀ q ∈ series Q 1, g (p*q) = g p + g q) (ht : g s.t = 0) :
    ∃ u v w : F, ∀ q ∈ series Q 1, g q = u * k.W 0 q + v * k.W 1 q + w * k.W 2 q := by
  choose r hr hk hW using fun j : ℕ => k.W_sur fun m => if m = j then 1 else 0
  have pick (u : F) (j : ℕ) : ∃ y ∈ series Q 1, s.k y = 0 ∧ g y = u * g (r j) ∧ ∀ m < 3, k.W m y = u * if m = j then 1 else 0 := by
    rcases scalar_cases u with rfl | rfl
    · exact ⟨1,one_mem _,Std.phi_zero s.k_mul,by rw [Std.phi_zero hg,zero_mul],fun m _ => by rw [Std.phi_zero (k.W_mul m),zero_mul]⟩
    · exact ⟨r j,hr j,hk j,by rw [one_mul],fun m hm => by rw [hW j m hm,one_mul]⟩
  refine ⟨g (r 0),g (r 1),g (r 2),fun q hq => ?_⟩
  obtain ⟨y0,m0,k0,g0,w0⟩ := pick (k.W 0 q) 0
  obtain ⟨y1,m1,k1,g1,w1⟩ := pick (k.W 1 q) 1
  obtain ⟨y2,m2,k2,g2,w2⟩ := pick (k.W 2 q) 2
  have tt : ∃ y ∈ series Q 1, s.k y = s.k q ∧ g y = 0 ∧ ∀ m < 3, k.W m y = 0 := by
    rcases scalar_cases (s.k q) with h | h
    · exact ⟨1,one_mem _,by rw [h]; exact Std.phi_zero s.k_mul,Std.phi_zero hg,fun m _ => Std.phi_zero (k.W_mul m)⟩
    · exact ⟨s.t,s.t1,by rw [h,s.k_t],ht,k.W_t⟩
  obtain ⟨y3,m3,k3,g3,w3⟩ := tt
  have e : q = y0*y1*y2*y3 := by
    refine k.ext_phi hq (mul_mem (mul_mem (mul_mem m0 m1) m2) m3) (fun m hm => ?_) ?_
    · rw [k.W_mul m _ (mul_mem (mul_mem m0 m1) m2) _ m3,k.W_mul m _ (mul_mem m0 m1) _ m2,k.W_mul m _ m0 _ m1,w0 m hm,w1 m hm,w2 m hm,w3 m hm]
      have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    · rw [s.k_mul _ (mul_mem (mul_mem m0 m1) m2) _ m3,s.k_mul _ (mul_mem m0 m1) _ m2,s.k_mul _ m0 _ m1,k0,k1,k2,k3]; ring
  conv_lhs => rw [e]
  rw [hg _ (mul_mem (mul_mem m0 m1) m2) _ m3,hg _ (mul_mem m0 m1) _ m2,hg _ m0 _ m1,g0,g1,g2,g3]
  ring

end Coords

namespace Chart

variable {Q : Type} [Group Q] {A : Q → F} {s s' : Std Q A} {y y' : Typ} {c c' : Bits}

theorem orbit_eq (k : Chart s y c) (k' : Chart s' y c') : Typ.orbit y c = Typ.orbit y c' := by
  have hty := (typ_eq k k').2
  obtain ⟨L,hL⟩ := k.trans k'.toCoords
  have sur (x : X) : ∃ q, (fun i : D => k'.X i q) = x := by
    obtain ⟨q,hq⟩ := k'.X_sur fun i => if h : i < 5 then x ⟨i,h⟩ else 0
    exact ⟨q,funext fun i => by rw [hq i i.isLt,dite_eq_left i.isLt]⟩
  -- W'₂ in den alten Koordinaten
  obtain ⟨u,v,w,hW⟩ := k.expand (k'.W_mul 2) (by rw [← Std.t_eq s s']; exact k'.W_t 2 (by decide))
  have w1 : w = 1 := by
    refine (scalar_cases w).resolve_left fun h => ?_
    obtain ⟨q,hq,_,h1⟩ := k'.W_sur fun m => if m = 2 then 1 else 0
    have h2 := hW q hq
    have a0 : s.a q = 0 := by rw [← Std.a_eq s s' hq,← k'.W0 q hq,h1 0 (by decide)]; rfl
    have b0 : s.b q = 0 := by
      have := Std.b_eq s s' hq
      rw [← k'.W1 q hq,h1 1 (by decide),a0,mul_zero,add_zero] at this; exact this.symm
    rw [h1 2 (by decide),h,k.W0 q hq,k.W1 q hq,a0,b0] at h2
    simp at h2
  subst w1
  obtain ⟨b,hb1,hb2⟩ := Typ.orbit_shift y c u v
  have main (x : X) : valQ (form c') x = valQ (form b) (L x) := by
    obtain ⟨q,rfl⟩ := sur x
    rw [hL,hb2,← k'.hc,← k.hc,hW _ (p1 q),k.W0 _ (p1 q),k.W1 _ (p1 q),s.a_sq,s.b_sq,← k.hC,one_mul,S.bool_add,Bool.xor_comm]
    rw [show k.X ((0:D):ℕ) q = A q from k.X0 q,show k.X ((1:D):ℕ) q = s.B q from k.X1 q]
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
  · refine Typ.orbit_linear y L (fun i hi x => ?_) b c' main
    rcases rk y i hi with rfl | rfl | ⟨hy,rfl⟩
    · exact L0 x
    · rw [L1,h0,zero_mul,add_zero]
    · exact L2 hy x
  · have hy : y ≠ 1 := fun h => by rw [hty h] at h0; exact zero_ne_one h0
    let T := transv 1 0 (by decide)
    let b2 := Mask.act 15 (shear 5 1 0) b
    have h2 (x : X) : valQ (form b2) x = valQ (form b) (T x) := S.act_shear b (i := 1) (j := 0) (by decide) x
    refine (Typ.orbit_flip y hy b b2 h2).trans ?_
    refine Typ.orbit_linear y (L.trans T) (fun i hi x => ?_) b2 c' fun x => ?_
    · rw [LinearEquiv.trans_apply,S.transv_apply]
      rcases rk y i hi with rfl | rfl | ⟨hy,rfl⟩
      · rw [L0]; simp
      · rw [L1,L0,h0,ite_eq_left rfl]; linear_combination (x 0) * (by decide : (2:F) = 0)
      · rw [L2 hy]; simp
    · rw [main,h2,LinearEquiv.trans_apply]
      exact congrArg _ (S.transv_twice (by decide : (1:D) ≠ 0) (L x)).symm

end Chart

namespace Coords

variable {Q : Type} [Group Q] {A : Q → F} {s : Std Q A} {d e : ℕ}

/-- Xᵢ := Xᵢ + Xⱼ mit i ≥ 2. -/
def shearX (k : Coords s d e) (i j : ℕ) (hi : 2 ≤ i) (hj : j < d) (hne : i ≠ j) : Coords s d e :=
  { k with
    X := fun m q => k.X m q + if m = i then k.X j q else 0
    X_mul := fun m p q => by rw [k.X_mul m]; split <;> [(rw [k.X_mul j]; ring); ring]
    X_span := fun q h => by
      have hh (m) (hm : m < d) (h0 : m ≠ i) : k.X m q = 0 := by have := h m hm; rwa [ite_eq_right h0,add_zero] at this
      refine k.X_span q fun m hm => ?_
      by_cases h0 : m = i
      · have := h m hm; rwa [ite_eq_left h0,hh j hj (Ne.symm hne),add_zero] at this
      · exact hh m hm h0
    X_sur := fun v => by
      obtain ⟨q,hq⟩ := k.X_sur fun m => v m + if m = i then v j else 0
      refine ⟨q,fun m hm => ?_⟩
      rw [hq m hm]
      split
      · rw [hq j hj,ite_eq_right (Ne.symm hne)]; linear_combination (v j) * (by decide : (2:F) = 0)
      · ring
    X0 := fun q => by rw [ite_eq_right (by omega),add_zero]; exact k.X0 q
    X1 := fun q => by rw [ite_eq_right (by omega),add_zero]; exact k.X1 q }

/-- W₂ := W₂ + uW₀ + vW₁. -/
def shearW (k : Coords s d 3) (u v : F) : Coords s d 3 :=
  { k with
    W := fun m q => k.W m q + if m = 2 then u * k.W 0 q + v * k.W 1 q else 0
    W_mul := fun m p hp q hq => by
      rw [k.W_mul m p hp q hq]
      split
      · rw [k.W_mul 0 p hp q hq,k.W_mul 1 p hp q hq]; ring
      · ring
    W_t := fun m hm => by rw [k.W_t m hm,k.W_t 0 (by decide),k.W_t 1 (by decide)]; simp
    W_span := fun q hq h hk => by
      have h0 := h 0 (by decide); have h1 := h 1 (by decide)
      simp at h0 h1
      refine k.W_span q hq (fun m hm => ?_) hk
      have := h m hm; rw [h0,h1] at this; simpa using this
    W_sur := fun v' => by
      obtain ⟨q,h1,h2,h3⟩ := k.W_sur fun m => v' m + if m = 2 then u * v' 0 + v * v' 1 else 0
      refine ⟨q,h1,h2,fun m hm => ?_⟩
      rw [h3 m hm]
      split
      · rw [h3 0 (by decide),h3 1 (by decide)]; simp; linear_combination (u * v' 0 + v * v' 1) * (by decide : (2:F) = 0)
      · ring
    W0 := fun q hq => by simpa using k.W0 q hq
    W1 := fun q hq => by simpa using k.W1 q hq }

end Coords

/-- B := B + A, zulässig, falls es p mit A = 0, B = 1, C = 0 gibt. -/
def Std.flip {Q : Type} [Group Q] {A : Q → F} (s : Std Q A) (p : Q) (h0 : A p = 0) (h1 : s.B p = 1) (h2 : s.C p = 0) : Std Q A :=
  { s with
    z := s.z*p
    B := fun x => s.B x + A x
    b := fun x => s.b x + s.a x
    B_mul := fun x y => by rw [s.B_mul,s.A_mul]; ring
    b_mul := fun x hx y hy => by rw [s.b_mul x hx y hy,s.a_mul x hx y hy]; ring
    A_z := by rw [s.A_mul,s.A_z,h0,add_zero]
    B_z := by rw [s.B_mul,s.A_mul,s.A_z,s.B_z,h0,h1]; decide
    C_z := by rw [s.C_mul,s.C_z,h2,add_zero]
    b_t := by rw [s.b_t,s.a_t,add_zero]
    b_sq := fun x => by rw [s.b_sq,s.a_sq]; ring
    k_sq := fun x hA hB => s.k_sq x hA (by rwa [hA,add_zero] at hB)
    act := fun w hw x => by
      rw [s.act w hw x]
      have : s.a w * (s.B x + A x) + (s.b w + s.a w) * A x = s.a w * s.B x + s.b w * A x := by
        linear_combination (s.a w * A x) * (by decide : (2:F) = 0)
      rw [this]
    B_out := ⟨p,h0,by rw [h1,h0,add_zero]⟩ }

namespace Coords

variable {Q : Type} [Group Q] {A : Q → F} {s : Std Q A} {d : ℕ}

def flip (k : Coords s d 3) (p : Q) (h0 : A p = 0) (h1 : s.B p = 1) (h2 : s.C p = 0) : Coords (s.flip p h0 h1 h2) d 3 where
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

end Coords

namespace Chart

variable {Q : Type} [Group Q] {A : Q → F} {s : Std Q A} {y : Typ} {c : Bits}

theorem move (k : Chart s y c) {g : Word} (hg : g ∈ y.genes) : ∃ s' : Std Q A, Nonempty (Chart s' y (Mask.act 15 g c)) := by
  have split : (∃ i j : D, y.rank ≤ i.val ∧ i ≠ j ∧ g = shear 5 i.val j.val) ∨ (y ≠ 1 ∧ g = shear 5 1 0) ∨ g = y.shiftA ∨ g = y.shiftB := by
    have : ∀ y : Typ, ∀ g ∈ y.genes, (∃ i j : D, y.rank ≤ i.val ∧ i ≠ j ∧ g = shear 5 i.val j.val) ∨ (y ≠ 1 ∧ g = shear 5 1 0) ∨
        g = y.shiftA ∨ g = y.shiftB := by decide +kernel
    exact this y g hg
  have cf (x x' : X) (h0 : x 0 = x' 0) (h1 : x 1 = x' 1) (h2 : y = 2 → x 2 = x' 2) : cform y x = cform y x' := by
    unfold cform
    split
    · exact h0
    split
    · rw [h0,h1]
    · rename_i a b
      rw [h0,h2 ((by decide : ∀ y : Typ, y ≠ 0 → y ≠ 1 → y = 2) y a b)]
  rcases split with ⟨i,j,hi,hne,rfl⟩ | ⟨hy,rfl⟩ | rfl | rfl
  · have i2 : 2 ≤ i.val := le_trans (by unfold Typ.rank; split <;> decide) hi
    refine ⟨s,⟨{ k.toCoords.shearX i.val j.val i2 j.isLt (fun h => hne (Fin.ext h)) with hC := fun q => ?_, hc := fun q => ?_ }⟩⟩
    · rw [k.hC]
      have low (m : D) (hm : m ≠ i) : k.X m q = k.X m q + (if m.val = i.val then k.X j q else 0) := by
        rw [ite_eq_right (fun h => hm (Fin.ext h)),add_zero]
      refine cf _ _ (low 0 ?_) (low 1 ?_) fun hy => low 2 ?_
      · rintro rfl; exact absurd i2 (by decide)
      · rintro rfl; exact absurd i2 (by decide)
      · rintro rfl; subst hy; exact absurd hi (by decide)
    · refine Eq.trans ?_ (S.act_shear c hne _).symm
      refine (k.hc q).trans (congrArg _ (funext fun m => ?_))
      rw [S.transv_apply]
      change _ = (k.X m q + if m.val = i.val then k.X j q else 0) + if i = m then (k.X j q + if j.val = i.val then k.X j q else 0) else 0
      by_cases h : i = m
      · subst h; rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_right (fun h => hne (Fin.ext h.symm)),add_zero,add_assoc,dbl,add_zero]
      · rw [ite_eq_right (fun h' => h (Fin.ext h'.symm)),ite_eq_right h,add_zero,add_zero]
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
    refine ⟨s.flip p h0 h1 h2,⟨{ k.toCoords.flip p h0 h1 h2 with hC := fun q => ?_, hc := fun q => ?_ }⟩⟩
    · refine (k.hC q).trans ?_
      unfold cform; rw [ite_eq_right hy,ite_eq_right hy]
      change _ = if y = 0 then k.X 0 q + 0 else k.X 0 q + 0 + (k.X 2 q + 0)
      simp
    · refine Eq.trans ?_ (S.act_shear c (i := 1) (j := 0) (by decide) _).symm
      change S.bool (k.W 2 (q^2) + 0) = _
      rw [add_zero]
      refine (k.hc q).trans (congrArg _ (funext fun m => ?_))
      rw [S.transv_apply]
      change _ = (k.X m q + if m.val = 1 then k.X 0 q else 0) + if 1 = m then (k.X 0 q + 0) else 0
      by_cases h : 1 = m
      · subst h; rw [ite_eq_left (show ((1:D):ℕ) = 1 from rfl),add_zero,add_assoc]; change _ = _ + (k.X 0 q + k.X 0 q); rw [dbl,add_zero]
      · rw [ite_eq_right (fun h' => h (Fin.ext h'.symm)),ite_eq_right h,add_zero,add_zero]
  · refine ⟨s,⟨{ k.toCoords.shearW 1 0 with hC := k.hC, hc := fun q => ?_ }⟩⟩
    rw [Typ.val_shiftA]
    change S.bool (k.W 2 (q^2) + (1 * k.W 0 (q^2) + 0 * k.W 1 (q^2))) = _
    rw [one_mul,zero_mul,add_zero,S.bool_add,k.hc,k.W0 _ (p1 q),s.a_sq,k.hC,← k.X0]; rfl
  · refine ⟨s,⟨{ k.toCoords.shearW 0 1 with hC := k.hC, hc := fun q => ?_ }⟩⟩
    rw [Typ.val_shiftB]
    change S.bool (k.W 2 (q^2) + (0 * k.W 0 (q^2) + 1 * k.W 1 (q^2))) = _
    rw [one_mul,zero_mul,zero_add,S.bool_add,k.hc,k.W1 _ (p1 q),s.b_sq,k.hC,← k.X1]; rfl

end Chart
end Gruppen2048.Chain.Two
