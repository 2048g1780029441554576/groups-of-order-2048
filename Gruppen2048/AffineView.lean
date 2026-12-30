module

public import Gruppen2048.AffineBase
import Mathlib.Tactic.Abel

/-!
# Übergang zwischen affinen Daten und parallelen Schnitten

Die Niveaus von λ werden als Kopien desselben Vektorraums parametrisiert.
Die beiden Translationen der Schnitte ergeben zusammen eine Scherung und
eine Translation des ursprünglichen Raums.
-/

@[expose] public section

namespace Gruppen2048.Binary.AffineScalar

variable {n : ℕ}

theorem onto {l : Vec n →ₗ[F] F} (h : l ≠ 0) : Function.Surjective l := by
  have hex : ∃ v, l v ≠ 0 := by
    by_contra! hh
    exact h (LinearMap.ext hh)
  obtain ⟨v,hv⟩ := hex
  exact fun a => ⟨a • v, by rw [map_smul, bit_one hv, smul_eq_mul, mul_one]⟩

theorem single_coords {l : Vec (n+1) →ₗ[F] F} (h : l ≠ 0) :
    ∃ e : (F × Vec n) ≃ₗ[F] Vec (n+1), ∀ b x, l (e (b,x)) = b := by
  obtain ⟨v,hv⟩ := onto h 1
  let s := (LinearMap.id : F →ₗ[F] F).smulRight v
  have hs (a : F) : l (s a) = a := by
    change l (a • v) = a
    rw [map_smul, hv, smul_eq_mul, mul_one]
  obtain ⟨e,j,he,hj⟩ := ScalarUpper.split_map (n := n) l s hs (by rw [Module.finrank_self])
  exact ⟨e, fun b x => by rw [he, map_add, hs, hj, add_zero]⟩

def View (D : Data (n+1)) (p : Sheets (Vec n)) : Prop :=
  ∃ e : (F × Vec n) ≃ₗ[F] Vec (n+1), (∀ b x, D.lam (e (b,x)) = b) ∧
    ∀ b x, D.q.val (e (b,x)) + D.eps = p.f b x

theorem data_view (D : Data (n+1)) : ∃ p, View D p := by
  obtain ⟨e,he⟩ := single_coords D.nonzero
  let g := e.toLinearMap.comp (LinearMap.inr F F (Vec n))
  let f := fun b x => D.q.val (e (b,x)) + D.eps
  have hq (x y) : B D.q.val x y = polar D.q.val x y := by
    simp [B, polar, norm, D.q.property.1]
  have hb (x y z) : B D.q.val (x+y) z = B D.q.val x z + B D.q.val y z := by
    simp only [hq, D.q.property.2]
  have hf (b x y) : B (f b) x y = B D.q.val (g x) (g y) := by
    have H : f b = fun x => D.q.val (g x + e (b,0)) + D.eps := by
      funext x
      change f b x = D.q.val (e (0,x) + e (b,0)) + D.eps
      rw [← map_add]
      simp [f]
    rw [H, B_const (fun x => D.q.val (g x + e (b,0))), B_affine hb]
  exact ⟨⟨f, fun b x y => (hf b x y).trans (hf 0 x y).symm, fun x y z => by
    rw [hf, hf, hf, map_add, hb]⟩, e, he, fun _ _ => rfl⟩

namespace Sheets

variable (p : Sheets (Vec n))

private def slope (x : Vec n) : F := norm (p.f 1) x - norm (p.f 0) x

private theorem slope_add (x y : Vec n) : p.slope (x+y) = p.slope x + p.slope y := by
  unfold slope
  rw [norm_add, norm_add, p.same 1]
  abel

private def glue (z : F × Vec n) : F := p.f z.1 z.2

private theorem glue_eval (a : F) (x : Vec n) :
    p.glue (a,x) = p.f 0 x + a * p.slope x + a * (p.f 1 0 - p.f 0 0) := by
  rcases bit a with rfl | rfl
  · simp [glue]
  · simp only [glue, slope, norm, one_mul]
    abel

private theorem glue_B (x y : F × Vec n) :
    B p.glue x y = B (p.f 0) x.2 y.2 + x.1 * p.slope y.2 + y.1 * p.slope x.2 := by
  rcases x with ⟨a,x⟩
  rcases y with ⟨b,y⟩
  rw [B_eval, B_eval]
  change p.glue (a+b,x+y) - p.glue (a,x) - p.glue (b,y) + p.f 0 0 =
    _ - _ - _ + p.f 0 0 + a * p.slope y + b * p.slope x
  simp only [glue_eval, slope_add, add_mul, mul_add]
  abel

private theorem glue_bil (x y z : F × Vec n) :
    B p.glue (x+y) z = B p.glue x z + B p.glue y z := by
  simp only [glue_B, Prod.snd_add, Prod.fst_add, p.bil, slope_add, mul_add, add_mul]
  abel

theorem view : ∃ D, View D p := by
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (R := F)
    (M := F × Vec n) (M' := Vec (n+1)) (by
      simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, add_comm])
  let l := (LinearMap.fst F F (Vec n)).comp e.symm.toLinearMap
  have hl (b x) : l (e (b,x)) = b := by simp [l]
  have hn : l ≠ 0 := by
    intro h
    simpa [h] using hl 1 0
  let q : Scalar (n+1) := ⟨fun x => norm p.glue (e.symm x),
    by simp [norm], fun x y z => by
      simpa only [B, polar, map_add] using p.glue_bil (e.symm x) (e.symm y) (e.symm z)⟩
  refine ⟨⟨l, hn, q, p.glue 0⟩, e, hl, ?_⟩
  intro b x
  change norm p.glue (e.symm (e (b,x))) + p.glue 0 = p.f b x
  rw [e.symm_apply_apply, norm, sub_add_cancel]
  rfl

end Sheets

variable {D E : Data (n+1)} {p r : Sheets (Vec n)}

theorem View.to_rel (hp : View D p) (hr : View E r) (h : Related D E) : p.Rel r := by
  obtain ⟨e,he,ke⟩ := hp
  obtain ⟨a,ha,ka⟩ := hr
  obtain ⟨g,v,hg,kg⟩ := h
  let W := e.trans (g.trans a.symm)
  have hw (b x) : (W (b,x)).1 = b := by
    rw [← ha (W (b,x)).1 (W (b,x)).2, Prod.mk.eta]
    change E.lam (a (a.symm (g (e (b,x))))) = b
    rw [a.apply_symm_apply, ← hg, he]
  let A := (LinearMap.snd F F (Vec n)).comp (W.toLinearMap.comp (LinearMap.inr F F (Vec n)))
  have hi : Function.Injective A := by
    intro x y h
    have j : W (0,x) = W (0,y) := Prod.ext ((hw 0 x).trans (hw 0 y).symm) h
    exact congrArg Prod.snd (W.injective j)
  let c := LinearEquiv.ofBijective A ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  refine ⟨(a.symm v).1, c, fun b => (W (b,0)).2 + (a.symm v).2, ?_⟩
  intro b x
  rw [← ke, kg, ← ka]
  have j : a.symm (g (e (b,x)) + v) =
      (b + (a.symm v).1, c x + ((W (b,0)).2 + (a.symm v).2)) := by
    rw [map_add]
    change W (b,x) + a.symm v = _
    apply Prod.ext
    · simp [hw]
    · have h' : W (b,x) = W (0,x) + W (b,0) := by rw [← map_add]; simp
      simp only [Prod.snd_add, h', add_assoc]
      rfl
  rw [← j, a.apply_symm_apply]

theorem View.of_rel (hp : View D p) (hr : View E r) (h : p.Rel r) : Related D E := by
  obtain ⟨e,he,ke⟩ := hp
  obtain ⟨a,ha,ka⟩ := hr
  obtain ⟨c,g,v,hg⟩ := h
  let j := (LinearMap.id : F →ₗ[F] F).smulRight (v 1 - v 0)
  let A := (LinearMap.fst F F (Vec n)).prod (j.coprod g.toLinearMap)
  have hA (b x) : A (b,x) = (b, j b + g x) := rfl
  have hi : Function.Injective A := by
    rintro ⟨b,x⟩ ⟨b',x'⟩ h
    rw [hA, hA, Prod.mk.injEq] at h
    obtain ⟨rfl,h⟩ := h
    rw [g.injective (add_left_cancel h)]
  let W := LinearEquiv.ofBijective A ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  refine ⟨e.symm.trans (W.trans a), a (c, v 0), ?_, ?_⟩
  · intro y
    obtain ⟨⟨b,x⟩, rfl⟩ := e.surjective y
    rw [LinearEquiv.trans_apply, e.symm_apply_apply]
    exact (he b x).trans (ha b (j b + g x)).symm
  · intro y
    obtain ⟨⟨b,x⟩, rfl⟩ := e.surjective y
    have hj : j b + v 0 = v b := by
      change b • (v 1 - v 0) + v 0 = v b
      rcases bit b with rfl | rfl <;> simp
    rw [LinearEquiv.trans_apply, e.symm_apply_apply, LinearEquiv.trans_apply, ← map_add,
      ke, hg]
    have h' : W (b,x) + (c, v 0) = (b+c,g x + v b) := by
      change (b, j b + g x) + (c, v 0) = _
      exact Prod.ext rfl (by simp only [Prod.snd_add, add_comm (j b) (g x), add_assoc, hj])
    rw [h', ka]

theorem Sheets.Catalog.card {I : Type} (C : Sheets.Catalog (Vec n) I) :
    Nat.card (Types (n+1)) = Nat.card I := by
  choose D hD using fun i => (C.reps i).view
  let f : I → Types (n+1) := fun i => orbit (D i)
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact C.distinct i j ((hD i).to_rel (hD j) ((orbit_eq _ _).mp h)).same
    · intro t
      obtain ⟨E,rfl⟩ := Quotient.exists_rep t
      obtain ⟨p,hp⟩ := data_view E
      obtain ⟨i,hi⟩ := C.covers p
      exact ⟨i, (orbit_eq _ _).mpr ((hD i).of_rel hp hi.symm)⟩
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

end Gruppen2048.Binary.AffineScalar
