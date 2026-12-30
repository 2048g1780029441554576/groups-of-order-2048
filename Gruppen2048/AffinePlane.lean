module

public import Gruppen2048.AffineBase
import Mathlib.Tactic.Abel

/-!
# Gemeinsames Abspalten einer hyperbolischen Ebene

Auf einer Ebene mit nichtausgearteter Polarform lassen sich die beiden
linearen Anteile unabhängig durch Translationen beseitigen. Die beiden
verbleibenden Konstanten werden den Restpolynomen zugeschlagen. Der Betrag
der gewichteten Summen verdoppelt sich, das Radikal bleibt unverändert.
-/

@[expose] public section

namespace Gruppen2048.Binary.AffineScalar.Sheets

variable {n : ℕ} {U V : Type} [AddCommGroup U] [AddCommGroup V]

abbrev Plane := F × F

def hyp (u : Plane) := u.1 * u.2

private theorem hyp_bil : ∀ a b c, B hyp (a+b) c = B hyp a c + B hyp b c := by
  decide

private theorem B_hyp (f : U → F) (x y : Plane × U) :
    B (fun z : Plane × U => hyp z.1 + f z.2) x y =
      B hyp x.1 y.1 + B f x.2 y.2 := by
  simp only [B_eval, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
  abel

def extend (p : Sheets U) : Sheets (Plane × U) where
  f b z := hyp z.1 + p.f b z.2
  same b x y := by rw [B_hyp, B_hyp, p.same b]
  bil x y z := by
    rw [B_hyp, B_hyp, B_hyp, Prod.fst_add, Prod.snd_add, hyp_bil, p.bil,
      add_add_add_comm]

theorem Rel.extend [Module F U] [Module F V] {p : Sheets U} {r : Sheets V} (h : Rel p r) :
    Rel p.extend r.extend := by
  obtain ⟨a,g,v,h⟩ := h
  refine ⟨a, (LinearEquiv.refl F Plane).prodCongr g, fun b => (0,v b), ?_⟩
  rintro b ⟨z,x⟩
  change hyp z + p.f b x = hyp (z+0) + r.f (b+a) (g x + v b)
  rw [h, add_zero]

theorem extend_rad (p : Sheets U) (x : Plane × U) :
    p.extend.Rad x ↔ x.1 = 0 ∧ p.Rad x.2 := by
  have hc : ∀ u : Plane, (∀ v, B hyp u v = 0) ↔ u = 0 := by decide
  unfold Rad
  simp only [extend, B_hyp]
  constructor
  · intro h
    exact ⟨(hc x.1).mp (fun v => by simpa using h (v,0)),
      fun v => by simpa using h (0,v)⟩
  · rintro ⟨hu,hv⟩ y
    rw [hu, B_zero_left, hv, zero_add]

theorem extend_rad_card (p : Sheets U) :
    Nat.card {x // p.extend.Rad x} = Nat.card {x // p.Rad x} := by
  refine Nat.card_congr {
    toFun := fun x => ⟨x.val.2, ((p.extend_rad _).mp x.property).2⟩
    invFun := fun x => ⟨(0,x.val), (p.extend_rad _).mpr ⟨rfl,x.property⟩⟩
    left_inv := fun x => Subtype.ext (Prod.ext ((p.extend_rad _).mp x.property).1.symm rfl)
    right_inv := fun _ => rfl
  }

theorem extend_agree (p : Sheets U) : p.extend.Agree ↔ p.Agree := by
  have hn (b x) : norm (p.extend.f b) (0,x) = norm (p.f b) x := by
    simp [norm, extend, hyp]
  constructor
  · intro k x hx b c
    rw [← hn, ← hn, k _ ((p.extend_rad (0,x)).mpr ⟨rfl,hx⟩) b c]
  · rintro k ⟨u,x⟩ hx b c
    obtain ⟨hu,hx⟩ := (p.extend_rad _).mp hx
    change u = 0 at hu
    subst u
    rw [hn, hn, k _ hx b c]

open ScalarLower (sign)

theorem extend_balance [Fintype U] (p : Sheets U) (b : F) :
    balance (p.extend.f b) = 2 * balance (p.f b) := by
  have hh : ∀ x y : F, sign (x+y) = sign x * sign y := by decide
  have hc : ∑ u, sign (hyp u) = 2 := by decide
  rw [balance, balance, Fintype.sum_prod_type, ← hc, Finset.sum_mul]
  simp only [extend, hh, Finset.mul_sum]

theorem Same.of_extend [Fintype U] [Fintype V] {p : Sheets U} {r : Sheets V}
    (h : Same p.extend r.extend) : Same p r := by
  obtain ⟨j, k, a, l⟩ := h
  rw [extend_rad_card, extend_rad_card] at j
  rw [extend_agree, extend_agree] at k
  refine ⟨j, k, a, fun b => ?_⟩
  have hl := l b
  rw [extend_balance, extend_balance] at hl
  omega

variable {d : ℕ}

private def polMap (p : Sheets (Vec d)) (x : Vec d) : Vec d →ₗ[F] F :=
  AddMonoidHom.toZModLinearMap 2 {
    toFun := fun y => B (p.f 0) y x
    map_zero' := B_zero_left _ _
    map_add' := fun a b => p.bil a b x
  }

theorem B_self (f : Vec d → F) (x : Vec d) : B f x x = 0 := by
  have h : x+x = 0 := by funext i; exact twice (x i)
  rw [B, polar, h, ← sub_add_eq_sub_sub, twice, sub_zero, norm, sub_self]

private theorem plane_value (p : Sheets (Vec d)) (x y : Vec d)
    (hxy : B (p.f 0) x y = 1) (b i j : F) :
    norm (p.f b) (i • x + j • y) =
      i*j + i*norm (p.f b) x + j*norm (p.f b) y := by
  have h : norm (p.f b) 0 = 0 := sub_self _
  rcases bit i with rfl | rfl <;> rcases bit j with rfl | rfl <;>
    simp [norm_add, p.same b, hxy, h]
  abel

/-- Nach orthogonaler Zerlegung normalisieren zwei individuelle
Translationen die Ebene, wobei sich die Restkonstanten ändern dürfen. -/
theorem split_plane (p : Sheets (Vec (n+2))) (hn : ¬ p.Flat) :
    ∃ r : Sheets (Vec n), Rel p r.extend := by
  unfold Flat at hn
  push Not at hn
  obtain ⟨x,y,h⟩ := hn
  have hxy := bit_one h
  let l := (polMap p y).prod (polMap p x)
  let s := ((LinearMap.id : F →ₗ[F] F).smulRight x).coprod
    ((LinearMap.id : F →ₗ[F] F).smulRight y)
  have px : l x = (1,0) := Prod.ext hxy (B_self _ x)
  have py : l y = (0,1) := Prod.ext (B_self _ y) ((B_symm _ y x).trans hxy)
  have hs (a : Plane) : l (s a) = a := by
    change l (a.1 • x + a.2 • y) = a
    rw [map_add, map_smul, map_smul, px, py]
    ext <;> simp
  obtain ⟨e, j, he, hj⟩ := ScalarUpper.split_map (n := n) l s hs (by
    rw [Module.finrank_prod, Module.finrank_self])
  let X := fun b => norm (p.f b) x
  let Y := fun b => norm (p.f b) y
  let r := p.pull j (fun b => X b * Y b)
  refine ⟨r, 0, e.symm, fun b => ((Y b,X b),0), ?_⟩
  intro b u
  obtain ⟨⟨⟨i,k⟩,z⟩,rfl⟩ := e.surjective u
  rw [e.symm_apply_apply, he, add_zero]
  have hpol : B (p.f b) (i • x + k • y) (j z) = 0 := by
    rw [p.same b]
    change polMap p (j z) (i • x + k • y) = 0
    have hu : polMap p (j z) x = 0 := (B_symm _ x _).trans (congrArg Prod.snd (hj z))
    have hv : polMap p (j z) y = 0 := (B_symm _ y _).trans (congrArg Prod.fst (hj z))
    rw [map_add, map_smul, map_smul, hu, hv, smul_zero, smul_zero, add_zero]
  change p.f b (i • x + k • y + j z) =
    (i + Y b) * (k + X b) + (p.f b (j (z+0)) + X b * Y b)
  rw [f_add (p.f b), hpol, add_zero, plane_value p x y hxy, add_zero]
  have hh : ∀ i k a b c : F, i*k+i*a+k*b+c=(i+b)*(k+a)+(c+a*b) := by decide
  exact hh _ _ _ _ _

/-- Ein fester Basiswechsel bringt die direkte Summe zurück auf den
Koordinatenraum der Dimension n+2. -/
theorem extend_in_vec (n : ℕ) :
    ∃ extendVec : Sheets (Vec n) → Sheets (Vec (n+2)), ∀ p, Rel (extendVec p) p.extend := by
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (R := F)
    (M := Vec (n+2)) (M' := Plane × Vec n) (by
      simp only [Plane, Module.finrank_prod, Module.finrank_self,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      omega)
  exact ⟨fun p => p.extend.pull e.toLinearMap 0, fun p => p.extend.pull_rel e⟩

end Gruppen2048.Binary.AffineScalar.Sheets
