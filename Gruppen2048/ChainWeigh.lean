module

public import Gruppen2048.ChainSingle

/-! # Die gewichtete Summe über die Lösungen zu festen Marken C, b, μ -/

@[expose] public section

namespace Gruppen2048.Chain.Cell

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold

variable {d m : ℕ} (P : First d) (C b u : Covec d)

/-- Für q = 0 erzwingt das kubische Gesetz τ = 0. -/
theorem tau_zero {t : Covec d} (h0 : b ≠ 0) (h1 : b ≠ C)
    (h : ∃ o, lawMap d (fill (t,0) (lineForm C b) + fill (C,1) o) = 0) : t = 0 := by
  obtain ⟨o,ho⟩ := h
  have hl : (single C b 0 t 0).Law o := by
    rw [single_law,map_zero,zero_add]; exact ho
  let D : Datum (Vec d) (Vec 1) := {
    sign := C.toAddMonoidHom
    root := b.toAddMonoidHom
    tau := t.toAddMonoidHom
    mid := scalarHom o
    act := 0
    form := 0
    top := fun _ _ => 0 }
  obtain ⟨T0,h2⟩ := exists_top D (by
    intro x v
    have h := hl x v
    have e1 : toField (pol (diag o) x v) = scalarHom o x v + scalarHom o v x := by
      rw [Binary.pol_diag,map_add]; rfl
    rw [e1] at h
    change C x * scalarHom o v v + (1 + C v) * (scalarHom o x v + scalarHom o v x) + t x * ((b v + C v) * b v)
      + t v * ((b x + C x) * b v + (b v + C v) * b x) + 0 + 0 = 0
    have e2 : (single C b 0 t 0).mu = 0 := LinearMap.ext fun v => LinearMap.ext fun w => zero_mul _
    rw [e2] at h
    exact h)
  obtain ⟨N,T,h3,h4,_⟩ := flatten h2
  have hs : ∀ v : Vec d, v ∈ ((D.retop T0).change N T).still := fun v w => rfl
  have hp := fun x y z => Datum.still_product h3 h4 (hs x) (hs y) (hs z)
  obtain ⟨y,hy⟩ : ∃ y, b y + C y ≠ 0 := by
    by_contra! hn
    exact h1 (LinearMap.ext fun v => CharTwo.add_eq_zero.mp (hn v))
  obtain ⟨z,hz⟩ : ∃ z, b z ≠ 0 := by
    by_contra! hn
    exact h0 (LinearMap.ext hn)
  refine LinearMap.ext fun x => ?_
  have := hp x y z
  change t x * ((b y + C y) * b z) = 0 at this
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h hy
    · exact absurd h hz

variable {C b} in
/-- Die beiden entarteten Lösungen. -/
theorem bad_iff (h0 : b ≠ 0) (h1 : b ≠ C) (hC : pullForm P C = C) (hu : pullForm P u = u) {s : F}
    (hb : pullForm P b = b + s • C) (E : Submodule F (Coeffs d)) (hE : lineForm C b ∈ E) (z : Small d) :
    (z ∈ sol P C b u E ∧ (z.1 = 0 ∨ z.1 = lineForm C b)) ↔ z = (0,0,0) ∨ z = (lineForm C b,u,0) := by
  have hQ : lineForm C b ≠ 0 := lineForm_ne_zero C b h0 h1
  have hfix : changeCoeffs P 1 (lineForm C b) = lineForm C b := by
    refine Third.diag_injective (funext fun v => toField_inj ?_)
    rw [Mark.diag_change,lineForm_diag,lineForm_diag,toField_from,toField_from]
    have e1 : b (P.symm v) = b v + s * C v := LinearMap.congr_fun hb v
    have e2 : C (P.symm v) = C v := LinearMap.congr_fun hC v
    rw [e1,e2]
    clear e1 e2 hb
    generalize b v = p; generalize C v = q
    revert p q s; decide
  have hx : ∀ x : F, x • lineForm C b = 0 → x = 0 := fun x h => (smul_eq_zero.mp h).resolve_right hQ
  have two : ∀ a : ArrayQ d, a + a = 0 := fun a => by
    rw [← two_smul F a,show (2:F) = 0 from two_eq,zero_smul]
  have z0 : fill ((0 : Covec d),(0:F)) = 0 := LinearMap.ext fun c => funext fun p => smul_zero _
  constructor
  · rintro ⟨h,h2⟩
    obtain ⟨q,t,x⟩ := z
    obtain ⟨_,e1,e2,o,e3⟩ := (mem_sol P C b u E q t x).mp h
    rcases h2 with h2 | h2
    · left
      change q = 0 at h2
      subst h2
      rw [map_zero,add_zero,zero_add] at e1
      obtain rfl := hx x e1
      rw [map_zero,zero_add] at e3
      rw [tau_zero C b h0 h1 ⟨o,e3⟩]
    · right
      change q = lineForm C b at h2
      subst h2
      rw [hfix,coeff_twice,zero_add] at e1
      obtain rfl := hx x e1
      have e4 : fill (u,(0:F)) (lineForm C b) + fill (t,0) (lineForm C b) = fill (u+t,0) (lineForm C b) := by
        rw [← fill_target,Prod.mk_add_mk,add_zero]
      rw [e4] at e3
      have e5 := tau_zero C b h0 h1 ⟨o,e3⟩
      have e6 : u = t := LinearMap.ext fun v => CharTwo.add_eq_zero.mp (LinearMap.congr_fun e5 v)
      rw [e6]
  · rintro (rfl | rfl)
    · exact ⟨Submodule.zero_mem _,Or.inl rfl⟩
    · refine ⟨(mem_sol P C b u E _ _ _).mpr ⟨hE,?_,?_,0,?_⟩,Or.inr rfl⟩
      · rw [hfix,coeff_twice,zero_smul,add_zero]
      · rw [hu,zero_smul,add_zero]
        exact LinearMap.ext fun v => CharTwo.add_self_eq_zero _
      · rw [two,map_zero,zero_add,map_zero]

/-- Lösungen, die zu Marken mit unabhängigen Quadraten gehören. -/
abbrev Proper := {z : Small d // z ∈ sol P C b u ⊤ ∧ ¬ (z.1 = 0 ∨ z.1 = lineForm C b)}

noncomputable def heavy (q : Coeffs d) : ℕ := 2 ^ Module.finrank F (Coeffs d ⧸ (base P C u ⊔ Submodule.span F {q}))

theorem heavy_twice (q : Coeffs d) [Decidable (q ∈ base P C u)] :
    2 * heavy P C u q = 2 ^ Module.finrank F (Coeffs d ⧸ base P C u) * (1 + if q ∈ base P C u then 1 else 0) := by
  unfold heavy
  by_cases h : q ∈ base P C u
  · rw [ite_eq_left h,sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)]; ring
  · rw [ite_eq_right h,add_zero,mul_one]
    have h1 := Submodule.finrank_sup_span_singleton h
    have h2 := (base P C u).finrank_quotient_add_finrank
    have h3 := (base P C u ⊔ Submodule.span F {q}).finrank_quotient_add_finrank
    rw [show Module.finrank F (Coeffs d ⧸ base P C u) = Module.finrank F (Coeffs d ⧸ (base P C u ⊔ Submodule.span F {q})) + 1 by omega,
      pow_succ,mul_comm]

variable {C b} in
theorem proper_sum (h0 : b ≠ 0) (h1 : b ≠ C) (hC : pullForm P C = C) (hu : pullForm P u = u) {s : F}
    (hb : pullForm P b = b + s • C) [Fintype (Proper P C b u)] :
    2 * ∑ z : Proper P C b u, heavy P C u z.1.1 = 2 ^ Module.finrank F (Coeffs d ⧸ base P C u) *
      (Nat.card (sol P C b u ⊤) + Nat.card (sol P C b u (base P C u)) - 4) := by
  classical
  have : Finite (Covec d) := Module.finite_of_finite F
  let _ : Fintype (Small d) := Fintype.ofFinite _
  have hne : ((0,0,0) : Small d) ≠ (lineForm C b,u,0) := fun h =>
    lineForm_ne_zero C b h0 h1 (congrArg Prod.fst h).symm
  have cnt : ∀ E : Submodule F (Coeffs d), lineForm C b ∈ E →
      (Finset.univ.filter fun z : Small d => z ∈ sol P C b u E ∧ ¬ (z.1 = 0 ∨ z.1 = lineForm C b)).card + 2 =
        Nat.card (sol P C b u E) := by
    intro E hE
    have e1 : (Finset.univ.filter fun z : Small d => z ∈ sol P C b u E ∧ (z.1 = 0 ∨ z.1 = lineForm C b)) =
        {(0,0,0),(lineForm C b,u,0)} := by
      ext z
      rw [Finset.mem_filter,bad_iff P u h0 h1 hC hu hb E hE z,Finset.mem_insert,Finset.mem_singleton]
      exact and_iff_right (Finset.mem_univ z)
    have e2 : Nat.card (sol P C b u E) = (Finset.univ.filter fun z : Small d => z ∈ sol P C b u E).card := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    have e3 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun z : Small d => z ∈ sol P C b u E)
      (fun z => z.1 = 0 ∨ z.1 = lineForm C b)
    rw [Finset.filter_filter,Finset.filter_filter,e1,Finset.card_pair hne] at e3
    rw [e2,← e3,add_comm]
  have c1 := cnt ⊤ trivial
  have c2 := cnt (base P C u) (line_mem P C b u)
  have hs : ∀ (E : Submodule F (Coeffs d)) (z : Small d), z ∈ sol P C b u E ↔ z ∈ sol P C b u ⊤ ∧ z.1 ∈ E := by
    intro E z
    obtain ⟨q,t,x⟩ := z
    rw [mem_sol,mem_sol]
    exact ⟨fun h => ⟨⟨trivial,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [Finset.mul_sum]
  simp only [heavy_twice]
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  congr 1
  have a1 : ∑ _z : Proper P C b u, 1 = (Finset.univ.filter fun z : Small d => z ∈ sol P C b u ⊤ ∧ ¬ (z.1 = 0 ∨ z.1 = lineForm C b)).card := by
    rw [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,← Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have a2 : ∑ z : Proper P C b u, (if z.1.1 ∈ base P C u then 1 else 0) =
      (Finset.univ.filter fun z : Small d => z ∈ sol P C b u (base P C u) ∧ ¬ (z.1 = 0 ∨ z.1 = lineForm C b)).card := by
    rw [Finset.card_filter]
    have h5 : ∑ z : Proper P C b u, (if z.1.1 ∈ base P C u then 1 else 0) =
        ∑ z ∈ Finset.univ.filter (fun z : Small d => z ∈ sol P C b u ⊤ ∧ ¬ (z.1 = 0 ∨ z.1 = lineForm C b)),
          (if z.1 ∈ base P C u then 1 else 0) :=
      (Finset.sum_subtype _ (fun z => by simp only [Finset.mem_filter,Finset.mem_univ,true_and])
        (fun z : Small d => if z.1 ∈ base P C u then 1 else 0)).symm
    rw [h5,Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h6 := hs (base P C u) z
    by_cases p1 : z ∈ sol P C b u ⊤ <;> by_cases p2 : z.1 ∈ base P C u <;>
      by_cases p3 : (z.1 = 0 ∨ z.1 = lineForm C b) <;> simp [h6,p1,p2,p3]
  rw [a1,a2]
  omega

end Gruppen2048.Chain.Cell
