module

public import Gruppen2048.Scalar
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.FinCases

/-!
# Obere Schranke für die Zahl skalarer quadratischer Formen

Ist ein isotroper Vektor außerhalb des Radikals vorhanden, lässt sich eine
hyperbolische Ebene abspalten. In allen übrigen Fällen liegt die Nullform,
eine nichtverschwindende Linearform oder eine anisotrope Ebene mit
verschwindender Restform vor.
-/

@[expose] public section

namespace Gruppen2048.Binary

namespace ScalarUpper

variable {d n : ℕ}

private theorem bit : ∀ a : F, a = 0 ∨ a = 1 := by decide

private theorem bit_one {a : F} (h : a ≠ 0) : a = 1 := (bit a).resolve_left h

private theorem pol_symm (q : Scalar d) (x y : Vec d) :
    polar q.val x y = polar q.val y x := by
  rw [polar, polar, add_comm x y, sub_right_comm]

private theorem pol_self (q : Scalar d) (x : Vec d) : polar q.val x x = 0 := by
  have hh : ∀ a : F, a + a = 0 := by decide
  have hx : x + x = 0 := by funext i; exact hh (x i)
  rw [polar, hx, q.property.1, ← sub_add_eq_sub_sub, hh, sub_zero]

private theorem q_add (q : Scalar d) (x y : Vec d) :
    q.val (x + y) = q.val x + q.val y + polar q.val x y := by
  rw [polar, ← sub_add_eq_sub_sub, add_sub_cancel]

private def polMap (q : Scalar d) (x : Vec d) : Vec d →ₗ[F] F :=
  AddMonoidHom.toZModLinearMap 2 {
    toFun := fun y => polar q.val y x
    map_zero' := by simp [polar, q.property.1]
    map_add' := fun a b => q.property.2 a b x
  }

variable {A : Type} [AddCommGroup A] [Module F A]

/-- Eine lineare Rechtsinverse liefert Koordinaten auf dem ganzen Raum.
Der zweite Faktor hat die Dimension des Kerns. -/
theorem split_map [Finite A] (p : Vec d →ₗ[F] A) (s : A →ₗ[F] Vec d)
    (hs : ∀ a, p (s a) = a) (hd : d = n + Module.finrank F A) :
    ∃ (e : (A × Vec n) ≃ₗ[F] Vec d) (j : Vec n →ₗ[F] Vec d),
      (∀ a z, e (a,z) = s a + j z) ∧ ∀ z, p (j z) = 0 := by
  let f := s.coprod (LinearMap.ker p).subtype
  have hf (a : A) (u : LinearMap.ker p) : p (f (a,u)) = a := by
    change p (s a + u.val) = a
    rw [map_add, hs, show p u.val = 0 from u.property, add_zero]
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨a,u⟩ ⟨b,v⟩ h
      have hab := congrArg p h
      rw [hf, hf] at hab
      subst b
      exact Prod.ext rfl (Subtype.ext (add_left_cancel (show s a + u.val = s a + v.val from h)))
    · intro v
      have hv : v - s (p v) ∈ LinearMap.ker p := by
        rw [LinearMap.mem_ker, map_sub, hs, sub_self]
      exact ⟨(p v, ⟨_, hv⟩), add_sub_cancel _ _⟩
  let e := LinearEquiv.ofBijective f hb
  have hr : Module.finrank F (Vec n) = Module.finrank F (LinearMap.ker p) := by
    have h := e.finrank_eq
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  obtain ⟨c⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hr
  exact ⟨((LinearEquiv.refl F A).prodCongr c).trans e,
    (LinearMap.ker p).subtype.comp c.toLinearMap, fun _ _ => rfl, fun z => (c z).property⟩

private def Splits (q : Scalar d) (f : A → F) (r : Vec n → F) : Prop :=
  ∃ e : (A × Vec n) ≃ₗ[F] Vec d, ∀ a z, q.val (e (a,z)) = f a + r z

private theorem split_equal {q q' : Scalar d} {f : A → F} {r r' : Vec n → F}
    (h : Splits q f r) (h' : Splits q' f r') (b : Vec n ≃ₗ[F] Vec n)
    (hb : ∀ z, r z = r' (b z)) : scalarClass q = scalarClass q' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine (scalarClass_eq q q').mpr ⟨e.symm.trans (((LinearEquiv.refl F A).prodCongr b).trans e'), ?_⟩
  intro x
  obtain ⟨⟨a,z⟩, rfl⟩ := e.surjective x
  rw [LinearEquiv.trans_apply, e.symm_apply_apply]
  change q.val (e (a,z)) = q'.val (e' (a,b z))
  rw [he, he', hb]

private theorem split_linear (q : Scalar (n+1)) (h : ∀ x y, polar q.val x y = 0)
    (v : Vec (n+1)) (hv : q.val v = 1) : Splits q id (fun _ : Vec n => 0) := by
  let p : Vec (n+1) →ₗ[F] F := AddMonoidHom.toZModLinearMap 2 {
    toFun := q.val
    map_zero' := q.property.1
    map_add' := fun x y => by rw [q_add, h, add_zero]
  }
  let s := (LinearMap.id : F →ₗ[F] F).smulRight v
  have hs (a : F) : p (s a) = a := by
    change p (a • v) = a
    rw [map_smul, show p v = 1 from hv, smul_eq_mul, mul_one]
  obtain ⟨e, j, he, hj⟩ := split_map (n := n) p s hs (by rw [Module.finrank_self])
  refine ⟨e, ?_⟩
  intro a z
  change p (e (a,z)) = a + 0
  rw [he, map_add, hs, hj]

/-- Für c = 0 die hyperbolische Ebene, für c = 1 die anisotrope Ebene. -/
private def plane (c : F) (u : F × F) := u.1 * u.2 + (u.1 + u.2) * c

private theorem plane_value (q : Scalar d) (x y : Vec d) (c : F)
    (hx : q.val x = c) (hy : q.val y = c) (hxy : polar q.val x y = 1) (i j : F) :
    q.val (i • x + j • y) = plane c (i,j) := by
  have hh : ∀ a : F, a + a = 0 := by decide
  rcases bit i with rfl | rfl <;> rcases bit j with rfl | rfl <;>
    simp [plane, q.property.1, hx, hy, q_add q x y, hxy, hh]

private theorem split_plane (q : Scalar (n+2)) (x y : Vec (n+2)) (c : F)
    (hx : q.val x = c) (hy : q.val y = c) (hxy : polar q.val x y = 1) :
    ∃ j : Vec n →ₗ[F] Vec (n+2),
      (∀ z, polar q.val (j z) x = 0 ∧ polar q.val (j z) y = 0) ∧
        Splits q (plane c) (fun z => q.val (j z)) := by
  let p := (polMap q y).prod (polMap q x)
  let s := ((LinearMap.id : F →ₗ[F] F).smulRight x).coprod
    ((LinearMap.id : F →ₗ[F] F).smulRight y)
  have px : p x = (1,0) := Prod.ext hxy (pol_self q x)
  have py : p y = (0,1) := Prod.ext (pol_self q y) ((pol_symm q y x).trans hxy)
  have hs (a : F × F) : p (s a) = a := by
    change p (a.1 • x + a.2 • y) = a
    rw [map_add, map_smul, map_smul, px, py]
    ext <;> simp
  obtain ⟨e, j, he, hj⟩ := split_map (n := n) p s hs (by
    rw [Module.finrank_prod, Module.finrank_self])
  have ho (z) : polar q.val (j z) x = 0 ∧ polar q.val (j z) y = 0 :=
    ⟨congrArg Prod.snd (hj z), congrArg Prod.fst (hj z)⟩
  refine ⟨j, ho, e, ?_⟩
  rintro ⟨i,j'⟩ z
  have hpol : polar q.val (i • x + j' • y) (j z) = 0 := by
    change polMap q (j z) (i • x + j' • y) = 0
    have hu : polMap q (j z) x = 0 := (pol_symm q x _).trans (ho z).1
    have hv : polMap q (j z) y = 0 := (pol_symm q y _).trans (ho z).2
    rw [map_add, map_smul, map_smul, hu, hv, smul_zero, smul_zero, add_zero]
  rw [he]
  change q.val (i • x + j' • y + j z) = _
  rw [q_add, hpol, add_zero, plane_value q x y c hx hy hxy]

private theorem restriction (q : Scalar d) (j : Vec n →ₗ[F] Vec d) :
    IsQuad (fun z => q.val (j z)) := by
  constructor
  · simp [q.property.1]
  · intro x y z
    simpa only [polar, map_add] using q.property.2 (j x) (j y) (j z)

/-- Drei mögliche Endfälle oder eine abspaltbare hyperbolische Ebene
mit dem Isomorphietyp der Restform als Kennzeichnung. -/
private def HasCode (q : Scalar (n+2)) : Fin 3 ⊕ ScalarTypes n → Prop
  | .inl 0 => ∀ x, q.val x = 0
  | .inl 1 => Splits q id (fun _ : Vec (n+1) => 0)
  | .inl 2 => Splits q (plane 1) (fun _ : Vec n => 0)
  | .inr c => ∃ r : Scalar n, scalarClass r = c ∧ Splits q (plane 0) r.val

private theorem code_eq (q q' : Scalar (n+2)) (c : Fin 3 ⊕ ScalarTypes n)
    (h : HasCode q c) (h' : HasCode q' c) : scalarClass q = scalarClass q' := by
  rcases c with i | c
  · fin_cases i
    · change ∀ x, q.val x = 0 at h
      change ∀ x, q'.val x = 0 at h'
      exact (scalarClass_eq q q').mpr ⟨LinearEquiv.refl _ _, fun x => (h x).trans (h' x).symm⟩
    · exact split_equal (f := id) (r := fun _ : Vec (n+1) => 0)
        (r' := fun _ : Vec (n+1) => 0) h h' (LinearEquiv.refl _ _) (fun _ => rfl)
    · exact split_equal (f := plane 1) (r := fun _ : Vec n => 0)
        (r' := fun _ : Vec n => 0) h h' (LinearEquiv.refl _ _) (fun _ => rfl)
  · obtain ⟨r, hr, hs⟩ := h
    obtain ⟨r', hr', hs'⟩ := h'
    obtain ⟨b,hb⟩ := (scalarClass_eq r r').mp (hr.trans hr'.symm)
    exact split_equal hs hs' b hb

private theorem hyperbolic_pair (q : Scalar d) (x y : Vec d)
    (hx : q.val x = 0) (hxy : polar q.val x y = 1) :
    ∃ v, q.val v = 0 ∧ polar q.val x v = 1 := by
  rcases bit (q.val y) with hy | hy
  · exact ⟨y, hy, hxy⟩
  refine ⟨x + y, ?_, ?_⟩
  · rw [q_add, hx, hy, hxy]
    decide
  · rw [pol_symm, q.property.2, pol_self, zero_add, pol_symm, hxy]

private theorem has_code (q : Scalar (n+2)) : ∃ c, HasCode q c := by
  by_cases h0 : ∀ x, q.val x = 0
  · exact ⟨.inl 0, h0⟩
  by_cases hlin : ∀ x y, polar q.val x y = 0
  · obtain ⟨v,hv⟩ := not_forall.mp h0
    exact ⟨.inl 1, split_linear q hlin v (bit_one hv)⟩
  by_cases hiso : ∃ x y, q.val x = 0 ∧ polar q.val x y = 1
  · obtain ⟨x,y,hx,hxy⟩ := hiso
    obtain ⟨v,hv,hxv⟩ := hyperbolic_pair q x y hx hxy
    obtain ⟨j,_,hs⟩ := split_plane q x v 0 hx hv hxv
    let r : Scalar n := ⟨fun z => q.val (j z), restriction q j⟩
    exact ⟨.inr (scalarClass r), r, rfl, hs⟩
  have ha (x y) (h : polar q.val x y = 1) : q.val x = 1 :=
    bit_one (fun hx => hiso ⟨x,y,hx,h⟩)
  obtain ⟨x,hx⟩ := not_forall.mp hlin
  obtain ⟨y,hy⟩ := not_forall.mp hx
  have hxy := bit_one hy
  have qx := ha x y hxy
  have qy := ha y x ((pol_symm q y x).trans hxy)
  obtain ⟨j,hj,hs⟩ := split_plane q x y 1 qx qy hxy
  have hz : (fun z => q.val (j z)) = fun _ => 0 := by
    funext z
    have hu : polar q.val (x + j z) y = 1 := by
      rw [q.property.2, hxy, (hj z).2, add_zero]
    have hv := ha _ _ hu
    rw [q_add, qx, pol_symm, (hj z).1, add_zero] at hv
    exact add_left_cancel (hv.trans (add_zero _).symm)
  rw [hz] at hs
  exact ⟨.inl 2, hs⟩

theorem step (n : ℕ) : Nat.card (ScalarTypes (n+2)) ≤ 3 + Nat.card (ScalarTypes n) := by
  let code : ScalarTypes (n+2) → Fin 3 ⊕ ScalarTypes n := fun t => (has_code t.out).choose
  have hinj : Function.Injective code := by
    intro x y he
    have hx : HasCode x.out (code x) := (has_code x.out).choose_spec
    have hy : HasCode y.out (code y) := (has_code y.out).choose_spec
    rw [he] at hx
    exact x.out_eq.symm.trans ((code_eq x.out y.out _ hx hy).trans y.out_eq)
  have hc := Nat.card_le_card_of_injective code hinj
  rwa [Nat.card_sum, Nat.card_fin] at hc

theorem zero : Nat.card (ScalarTypes 0) = 1 := by
  let q : Scalar 0 := ⟨fun _ => 0, by simp [IsQuad, polar]⟩
  refine Nat.card_eq_one_iff_exists.mpr ⟨scalarClass q, ?_⟩
  intro t
  refine t.out_eq.symm.trans ((scalarClass_eq t.out q).mpr ⟨LinearEquiv.refl _ _, ?_⟩)
  intro x
  rw [Subsingleton.elim x 0]
  exact t.out.property.1

end ScalarUpper

/-- In jeder geraden Dimension ergibt das Abspalten hyperbolischer Ebenen
eine lineare obere Schranke für die Zahl der Äquivalenzklassen. -/
theorem scalar_upper_even (n : ℕ) : Nat.card (ScalarTypes (2*n)) ≤ 3*n+1 := by
  induction n with
  | zero => rw [Nat.mul_zero, ScalarUpper.zero]
  | succ n ih =>
    rw [Nat.mul_succ]
    exact (ScalarUpper.step (2*n)).trans (by omega)

theorem scalar_upper : Nat.card (ScalarTypes 10) ≤ 16 := scalar_upper_even 5

end Gruppen2048.Binary
