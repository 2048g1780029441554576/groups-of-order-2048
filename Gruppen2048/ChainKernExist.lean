module

public import Gruppen2048.ChainKernLift

/-! # Existenz von Koordinaten für beliebige d, e -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC

open scoped commutatorElement

namespace Std

variable {Q : Type} [Group Q] {A : Q → F} (s : Std Q A)

/-- Ein Gruppenteil, dessen Quadrate verschwinden, als F-Raum. -/
theorem space {G : Type} [Group G] [Finite G] {n r : ℕ} (hc : Nat.card G = 2^n) (comm : ∀ x y : G, x*y = y*x) (sq1 : ∀ x : G, x*x = 1)
    (h : Fin r → G → F) (hm : ∀ i x y, h i (x*y) = h i x + h i y) (hs : ∀ v : Fin r → F, ∃ x, ∀ i, h i x = v i) :
    ∃ hr : r ≤ n, ∃ E : G → Fin n → F, (∀ x y i, E (x*y) i = E x i + E y i) ∧ Function.Bijective E ∧
      ∀ (i : Fin r) x, E x (Fin.castLE hr i) = h i x := by
  let cg : CommGroup G := { (inferInstance : Group G) with mul_comm := comm }
  let M := Additive G
  let ac : AddCommGroup M := @Additive.addCommGroup G cg
  let md : Module F M := AddCommGroup.zmodModule (n := 2) (fun x : M => by rw [two_nsmul]; exact sq1 x)
  have fm : Finite M := inferInstanceAs (Finite G)
  let h' : Fin r → M →ₗ[F] F := fun i =>
    AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' (fun x : M => h i x) (fun x y => hm i x y))
  obtain ⟨hr,E,hE⟩ := adapt (M := M) (n := n) hc h' (fun v => by
    obtain ⟨x,hx⟩ := hs v
    exact ⟨x,funext hx⟩)
  exact ⟨hr,fun x => E x,fun x y i => congrFun (map_add E (Additive.ofMul x) (Additive.ofMul y)) i,E.bijective,fun i x => hE i x⟩

theorem exists_coords [Finite Q] {d e : ℕ} (h1 : Nat.card (Q ⧸ series Q 1) = 2^d) (h2 : Nat.card (series Q 1) = 2^(e+1)) :
    ∃ c : Coords s d e, (∀ q, s.C q = A q) ∨ (∀ q, s.C q = A q + s.B q) ∨ (3 ≤ d ∧ ∀ q, s.C q = c.X 0 q + c.X 2 q) := by
  obtain ⟨p,p0,p1⟩ := s.B_out
  -- Φ
  have hW : ∀ v : Fin 3 → F, ∃ x : series Q 1, ∀ i, (![fun x : series Q 1 => s.a x.val,fun x => s.b x.val,fun x => s.k x.val] : Fin 3 → series Q 1 → F) i x = v i := by
    obtain ⟨w,hw,wa,wb⟩ : ∃ w ∈ series Q 1, s.a w = 0 ∧ s.b w = 1 := by
      rcases scalar_cases (s.C p) with h | h
      · refine ⟨(p*s.z)^2*s.z^2,mul_mem (Chain.Two.p1 _) (Chain.Two.p1 _),?_,?_⟩
        · rw [s.a_mul _ (Chain.Two.p1 _) _ (Chain.Two.p1 _),s.a_sq,s.a_sq,s.C_mul,s.A_mul,h,p0,s.C_z,s.A_z]; decide
        · rw [s.b_mul _ (Chain.Two.p1 _) _ (Chain.Two.p1 _),s.b_sq,s.b_sq,s.C_mul,s.B_mul,h,p1,s.C_z,s.B_z]; decide
      · exact ⟨p^2,Chain.Two.p1 p,by rw [s.a_sq,p0,mul_zero],by rw [s.b_sq,h,p1,mul_one]⟩
    have hz := s.z2_mem
    have za := s.a_z2
    have zb : s.b (s.z^2) = 0 := by rw [s.b_sq,s.B_z,mul_zero]
    have ht := s.t1
    -- Vielfache
    have pick (u : F) (g : Q) (hg : g ∈ series Q 1) : ∃ r ∈ series Q 1, s.a r = u * s.a g ∧ s.b r = u * s.b g ∧ s.k r = u * s.k g := by
      rcases scalar_cases u with rfl | rfl
      · exact ⟨1,one_mem _,by rw [phi_zero s.a_mul,zero_mul],by rw [phi_zero s.b_mul,zero_mul],by rw [phi_zero s.k_mul,zero_mul]⟩
      · exact ⟨g,hg,by rw [one_mul],by rw [one_mul],by rw [one_mul]⟩
    intro v
    obtain ⟨r0,m0,a0,b0,k0⟩ := pick (v 0) _ hz
    obtain ⟨r1,m1,a1,b1,k1⟩ := pick (v 1) _ hw
    obtain ⟨r2,m2,a2,b2,k2⟩ := pick (v 2 + s.k r0 + s.k r1) _ ht
    refine ⟨⟨r0*r1*r2,mul_mem (mul_mem m0 m1) m2⟩,fun i => ?_⟩
    fin_cases i
    · change s.a (r0*r1*r2) = v 0
      rw [s.a_mul _ (mul_mem m0 m1) _ m2,s.a_mul _ m0 _ m1,a0,a1,a2,za,wa,s.a_t]; ring
    · change s.b (r0*r1*r2) = v 1
      rw [s.b_mul _ (mul_mem m0 m1) _ m2,s.b_mul _ m0 _ m1,b0,b1,b2,zb,wb,s.b_t]; ring
    · change s.k (r0*r1*r2) = v 2
      rw [s.k_mul _ (mul_mem m0 m1) _ m2,s.k_mul _ m0 _ m1,k2,s.k_t]
      linear_combination (s.k r0 + s.k r1) * (by decide : (2:F) = 0)
  obtain ⟨e3,E,E_mul,E_bij,hE⟩ := space (G := series Q 1) h2 (fun x y => Subtype.ext (s.comm _ x.property _ y.property))
    (fun x => Subtype.ext (by have := s.sq_one _ x.property; rwa [sq] at this)) _ (by
      intro i x y; fin_cases i
      · exact s.a_mul _ x.property _ y.property
      · exact s.b_mul _ x.property _ y.property
      · exact s.k_mul _ x.property _ y.property) hW
  have e2 : 2 ≤ e := by omega
  -- Stelle der Koordinate m: 0,1 fest, danach um eins verschoben
  let pos (m : ℕ) : Fin (e+1) := if h : m < e then (if m < 2 then ⟨m,by omega⟩ else ⟨m+1,by omega⟩) else 0
  let kk : Fin (e+1) := ⟨2,by omega⟩
  let tt : series Q 1 := ⟨s.t,s.t1⟩
  have Ea (x) : E x ⟨0,by omega⟩ = s.a x.val := hE 0 x
  have Eb (x) : E x ⟨1,by omega⟩ = s.b x.val := hE 1 x
  have Ek (x) : E x kk = s.k x.val := hE 2 x
  classical
  let W (m : ℕ) (q : Q) : F := if h : q ∈ series Q 1 then E ⟨q,h⟩ (pos m) + (if m < 2 then 0 else E tt (pos m) * s.k q) else 0
  have hWd (m) {q} (h : q ∈ series Q 1) : W m q = E ⟨q,h⟩ (pos m) + (if m < 2 then 0 else E tt (pos m) * s.k q) := dite_eq_left h
  have pos0 : pos 0 = ⟨0,by omega⟩ := by simp [pos,show 0 < e by omega]
  have pos1 : pos 1 = ⟨1,by omega⟩ := by simp [pos,show 1 < e by omega]
  have pos2 {m} (h : m < e) (h2 : ¬ m < 2) : pos m = ⟨m+1,by omega⟩ := by simp only [pos,dite_eq_left h,ite_eq_right h2]
  -- Q/Φ
  have mk_eq {x y : Q} : (QuotientGroup.mk x : Q ⧸ series Q 1) = QuotientGroup.mk y ↔ x⁻¹*y ∈ series Q 1 := QuotientGroup.eq
  let lift (g : Q → F) (hg : ∀ x y, g (x*y) = g x + g y) : Q ⧸ series Q 1 → F := Quotient.lift g fun x y h => by
    have h1 := hom_zero hg (mk_eq.mp (Quotient.sound h))
    rw [hg,hom_inv hg] at h1; exact CharTwo.add_eq_zero.mp h1
  have base {r : ℕ} (g : Fin r → Q → F) (hg : ∀ i x y, g i (x*y) = g i x + g i y) (hs : ∀ v : Fin r → F, ∃ x, ∀ i, g i x = v i) :
      ∃ hr : r ≤ d, ∃ X : ℕ → Q → F, (∀ i p q, X i (p*q) = X i p + X i q) ∧ (∀ q, (∀ i < d, X i q = 0) → q ∈ series Q 1) ∧
        (∀ v : ℕ → F, ∃ q, ∀ i < d, X i q = v i) ∧ ∀ i : Fin r, ∀ q, X i q = g i q := by
    obtain ⟨hr,E,E_mul,E_bij,hE⟩ := space (G := Q ⧸ series Q 1) h1 (by
      rintro ⟨x⟩ ⟨y⟩
      refine mk_eq.mpr ?_
      have : (x*y)⁻¹*(y*x) = ⁅y⁻¹,x⁻¹⁆ := by rw [commutatorElement_def]; group
      rw [this]; exact Chain.Two.c1 _ _) (by
      rintro ⟨x⟩
      refine (QuotientGroup.eq_one_iff (N := series Q 1) (x*x)).mpr ?_
      rw [← sq]; exact Chain.Two.p1 x) (fun i => lift (g i) (hg i)) (by rintro i ⟨x⟩ ⟨y⟩; exact hg i x y) (fun v => by
        obtain ⟨x,hx⟩ := hs v; exact ⟨QuotientGroup.mk x,hx⟩)
    refine ⟨hr,fun i q => if h : i < d then E (QuotientGroup.mk q) ⟨i,h⟩ else 0,?_,?_,?_,?_⟩
    · intro i p q; dsimp only; split
      · exact E_mul (QuotientGroup.mk p) (QuotientGroup.mk q) _
      · rw [add_zero]
    · intro q hq
      refine (QuotientGroup.eq_one_iff (N := series Q 1) q).mp (E_bij.1 (funext fun i => ?_))
      have h1 := hq i i.isLt
      have h2 := E_mul 1 1 i
      rw [one_mul,left_eq_add] at h2
      rw [h2]; simpa using h1
    · intro v
      obtain ⟨⟨q⟩,hq⟩ := E_bij.2 fun i => v i
      exact ⟨q,fun i hi => by dsimp only; rw [dite_eq_left hi]; exact congrFun hq ⟨i,hi⟩⟩
    · intro i q
      have : i.val < d := by omega
      dsimp only; rw [dite_eq_left this]; exact hE i _
  have fin (X : ℕ → Q → F) (d2 : 2 ≤ d) (X_mul : ∀ i p q, X i (p*q) = X i p + X i q) (X_span : ∀ q, (∀ i < d, X i q = 0) → q ∈ series Q 1)
      (X_sur : ∀ v : ℕ → F, ∃ q, ∀ i < d, X i q = v i) (X0 : ∀ q, X 0 q = A q) (X1 : ∀ q, X 1 q = s.B q) :
      ∃ c : Coords s d e, c.X = X := by
    refine ⟨{ X := X, W := W, two := d2, two' := e2, X_mul := X_mul, X_span := X_span, X_sur := X_sur, X0 := X0, X1 := X1
              W_mul := ?_, W_t := ?_, W_span := ?_, W_sur := ?_, W0 := ?_, W1 := ?_ },rfl⟩
    · intro m p hp q hq
      have h0 := E_mul ⟨p,hp⟩ ⟨q,hq⟩ (pos m)
      have h0 : E ⟨p*q,mul_mem hp hq⟩ (pos m) = _ := h0
      rw [hWd m hp,hWd m hq,hWd m (mul_mem hp hq),h0,s.k_mul _ hp _ hq]
      split <;> ring
    · intro m hm
      rw [hWd m s.t1]
      split
      · rename_i h
        have : m = 0 ∨ m = 1 := by omega
        rcases this with rfl | rfl
        · rw [pos0,Ea]; exact (add_zero _).trans s.a_t
        · rw [pos1,Eb]; exact (add_zero _).trans s.b_t
      · rw [s.k_t,mul_one]; exact dbl _
    · intro q hq h0 hk
      have h3 : E ⟨q,hq⟩ = E 1 := by
        funext i
        have h1 := E_mul 1 1 i
        rw [one_mul,left_eq_add] at h1
        rw [h1]
        by_cases i0 : i.val < 2
        · have := h0 i.val (by omega)
          rw [hWd _ hq,ite_eq_left i0,add_zero] at this
          rw [← this]; congr 1
          have : i.val = 0 ∨ i.val = 1 := by omega
          rcases this with h | h <;> rw [h] <;> [rw [pos0]; rw [pos1]] <;> exact Fin.ext h
        by_cases i2 : i.val = 2
        · have : i = kk := Fin.ext i2
          rw [this,Ek]; exact hk
        · have h4 := h0 (i.val-1) (by omega)
          rw [hWd _ hq,ite_eq_right (by omega),hk,mul_zero,add_zero,pos2 (by omega) (by omega)] at h4
          rw [← h4]; congr 1; exact Fin.ext (by simp; omega)
      exact congrArg Subtype.val (E_bij.1 h3)
    · intro v
      obtain ⟨⟨q,hq⟩,h⟩ := E_bij.2 fun i => if i.val < 2 then v i.val else if i.val = 2 then 0 else v (i.val-1)
      have hk : s.k q = 0 := by
        have := congrFun h kk; rw [Ek] at this; simpa [kk] using this
      refine ⟨q,hq,hk,fun m hm => ?_⟩
      rw [hWd m hq,hk,mul_zero,h]
      by_cases m2 : m < 2
      · have : m = 0 ∨ m = 1 := by omega
        rcases this with rfl | rfl
        · rw [pos0]; simp
        · rw [pos1]; simp
      · rw [pos2 hm m2]; simp [m2,show ¬ m+1 < 2 by omega,show ¬ m+1 = 2 by omega]
    · intro q hq; rw [hWd 0 hq,pos0,Ea]; exact add_zero _
    · intro q hq; rw [hWd 1 hq,pos1,Eb]; exact add_zero _
  have vals (u v : F) (g : Q → F) (hg : ∀ x y, g (x*y) = g x + g y) : ∃ x, A x = u ∧ s.B x = v ∧ g x = u * g s.z + v * g p := by
    have g1 : g 1 = 0 := by have := hg 1 1; rwa [one_mul,left_eq_add] at this
    have A1 : A 1 = 0 := by have := s.A_mul 1 1; rwa [one_mul,left_eq_add] at this
    have B1 : s.B 1 = 0 := by have := s.B_mul 1 1; rwa [one_mul,left_eq_add] at this
    rcases scalar_cases u with rfl | rfl <;> rcases scalar_cases v with rfl | rfl
    · exact ⟨1,A1,B1,by rw [g1]; ring⟩
    · exact ⟨p,p0,p1,by ring⟩
    · exact ⟨s.z,s.A_z,s.B_z,by ring⟩
    · exact ⟨s.z*p,by rw [s.A_mul,s.A_z,p0,add_zero],by rw [s.B_mul,s.B_z,p1,zero_add],by rw [hg]; ring⟩
  by_cases hy : ∃ r, A r = 0 ∧ s.B r = 0 ∧ s.C r = 1
  · obtain ⟨r,r0,r1,r2⟩ := hy
    obtain ⟨d3,X,X1,X2,X3,X4⟩ := base (r := 3) ![A,s.B,fun q => s.C q + A q] (by
      intro i x y; fin_cases i
      · exact s.A_mul x y
      · exact s.B_mul x y
      · change s.C (x*y) + A (x*y) = _; rw [s.C_mul,s.A_mul]; change _ = (s.C x + A x) + (s.C y + A y); ring) (by
      intro v
      obtain ⟨x,x0,x1,x2⟩ := vals (v 0) (v 1) (fun q => s.C q + A q) (fun x y => by rw [s.C_mul,s.A_mul]; ring)
      rcases scalar_cases (v 2 + (s.C x + A x)) with h | h
      · refine ⟨x,fun i => ?_⟩
        fin_cases i
        · exact x0
        · exact x1
        · exact (CharTwo.add_eq_zero.mp h).symm
      · refine ⟨x*r,fun i => ?_⟩
        fin_cases i
        · change A (x*r) = v 0; rw [s.A_mul,x0,r0,add_zero]
        · change s.B (x*r) = v 1; rw [s.B_mul,x1,r1,add_zero]
        · change s.C (x*r) + A (x*r) = v 2
          rw [s.C_mul,s.A_mul,r0,r2]
          linear_combination (s.C x + A x) * (by decide : (2:F) = 0) - h)
    obtain ⟨c,rfl⟩ := fin X (by omega) X1 X2 X3 (X4 0) (X4 1)
    refine ⟨c,.inr (.inr ⟨d3,fun q => ?_⟩)⟩
    have h0 : c.X 0 q = A q := X4 0 q
    have h2 : c.X 2 q = s.C q + A q := X4 2 q
    rw [h0,h2]; linear_combination (-A q) * (by decide : (2:F) = 0)
  · obtain ⟨d2,X,X1,X2,X3,X4⟩ := base (r := 2) ![A,s.B] (by
      intro i x y; fin_cases i
      · exact s.A_mul x y
      · exact s.B_mul x y) (by
      intro v
      obtain ⟨x,x0,x1,_⟩ := vals (v 0) (v 1) A s.A_mul
      refine ⟨x,fun i => ?_⟩
      fin_cases i
      · exact x0
      · exact x1)
    obtain ⟨c,rfl⟩ := fin X d2 X1 X2 X3 (X4 0) (X4 1)
    have low (q) (h1 : A q = 0) (h2 : s.B q = 0) : s.C q = 0 := (scalar_cases _).resolve_right fun h => hy ⟨q,h1,h2,h⟩
    have hC (q) : s.C q = A q + s.B q * s.C p := by
      obtain ⟨x,x0,x1,x2⟩ := vals (A q) (s.B q) s.C s.C_mul
      have := low (q*x) (by rw [s.A_mul,x0]; exact dbl _) (by rw [s.B_mul,x1]; exact dbl _)
      rw [s.C_mul,x2,s.C_z,mul_one] at this
      exact CharTwo.add_eq_zero.mp this
    refine ⟨c,?_⟩
    rcases scalar_cases (s.C p) with h | h
    · exact .inl fun q => by rw [hC,h,mul_zero,add_zero]
    · exact .inr (.inl fun q => by rw [hC,h,mul_one])

end Std
end Gruppen2048.Chain.Two
