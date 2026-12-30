module

public import Gruppen2048.ChainKeys

/-! # Das lineare System für beliebige Breite der zweiten Schicht -/

@[expose] public section

namespace Gruppen2048.Chain.Many

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold Gruppen2048.Chain.Cell

variable {d k l : ℕ}

theorem kernel_ranks {X Y Z : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
    [Module.Finite F X] [Module.Finite F Y] (f : (X × Y) →ₗ[F] Z) :
    Module.finrank F ((LinearMap.ker f).map (LinearMap.fst F X Y)) + Module.finrank F ((LinearMap.ker f).comap (LinearMap.inr F X Y)) +
      Module.finrank F (LinearMap.range f) = Module.finrank F X + Module.finrank F Y := by
  have h1 := prod_rank (LinearMap.ker f)
  have h2 := f.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at h2
  omega

abbrev Forms (d k : ℕ) := Fin k → Coeffs d

/-- Die Linearkombination der Formen mit Koeffizienten y. -/
def comb (y : Vec k) : Forms d k →ₗ[F] Coeffs d := ∑ j, y j • LinearMap.proj j

theorem comb_apply (y : Vec k) (q : Forms d k) : comb y q = ∑ j, y j • q j := by
  rw [comb,LinearMap.sum_apply]; rfl

def combAt (q : Forms d k) : Vec k →ₗ[F] Coeffs d where
  toFun y := comb y q
  map_add' a b := by simp only [comb_apply,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' t a := by simp only [comb_apply,Pi.smul_apply,smul_assoc,Finset.smul_sum]; rfl

variable (P : First d) (A : First k) (C b : Covec d) (u : Fin k → Covec d)

/-- Der Wechsel in K: q ↦ A(q ∘ P⁻¹). -/
def turnQ : Forms d k →ₗ[F] Forms d k :=
  LinearMap.pi fun i => (changeCoeffs P 1).comp (comb fun j => A (unit j) i)

def spreadX : Vec k →ₗ[F] Forms d k := LinearMap.pi fun i => LinearMap.toSpanSingleton F _ (lineForm C b) ∘ₗ LinearMap.proj i

def muX : Vec k →ₗ[F] Covec d := ∑ j, LinearMap.toSpanSingleton F _ (u j) ∘ₗ LinearMap.proj j

noncomputable def lawQ : Forms d k →ₗ[F] Laws d := ∑ j, ((lawMap d).comp (fill (u j,0))) ∘ₗ LinearMap.proj j

abbrev Point (d k : ℕ) := Forms d k × Covec d × Vec k

/-- Die Lösungen (q,τ,x). -/
def Solves (z : Point d k) : Prop :=
  z.1 + turnQ P A z.1 + spreadX C b z.2.2 = 0 ∧ z.2.1 + moveForm P z.2.1 + muX u z.2.2 = 0 ∧
    ∃ o, lawQ u z.1 + lawMap d (fillTau C b z.2.1) + lawMap d (fill (C,1) o) = 0

/-- Bedingung mit den zusätzlichen Forderungen y·q ∈ B und L·q ⊆ ⟨Q⟩. -/
def Meets (B : Submodule F (Coeffs d)) (y : Vec k) (L : Fin l → Vec k) (z : Point d k) : Prop :=
  Solves P A C b u z ∧ comb y z.1 ∈ B ∧ ∀ a, comb (L a) z.1 ∈ Submodule.span F {lineForm C b}

abbrev Side (d l : ℕ) (B : Submodule F (Coeffs d)) := Coeffs d × (B × (Fin l → F))
abbrev Wide (d k l : ℕ) := Laws d × (Forms d k × (Covec d × (Coeffs d × Forms d l)))

instance wideGroup1 : AddCommGroup (Coeffs d × Forms d l) := inferInstance
instance wideGroup2 : AddCommGroup (Covec d × (Coeffs d × Forms d l)) := inferInstance
instance wideGroup3 : AddCommGroup (Forms d k × (Covec d × (Coeffs d × Forms d l))) := inferInstance
instance wideGroup : AddCommGroup (Wide d k l) := inferInstance

variable (B : Submodule F (Coeffs d)) (y : Vec k) (L : Fin l → Vec k)

noncomputable def colQ : Forms d k →ₗ[F] Wide d k l :=
  (lawQ u).prod ((LinearMap.id + turnQ P A).prod (LinearMap.prod 0 ((comb y).prod (LinearMap.pi fun a => comb (L a)))))
noncomputable def colT : Covec d →ₗ[F] Wide d k l :=
  ((lawMap d).comp (fillTau C b)).prod (LinearMap.prod 0 ((LinearMap.id + moveForm P).prod 0))
noncomputable def colX : Vec k →ₗ[F] Wide d k l := LinearMap.prod 0 ((spreadX C b).prod ((muX u).prod 0))
noncomputable def colO : Coeffs d →ₗ[F] Wide d k l := ((lawMap d).comp (fill (C,1))).prod 0
def colB : B →ₗ[F] Wide d k l := LinearMap.prod 0 (LinearMap.prod 0 (LinearMap.prod 0 (B.subtype.prod 0)))
noncomputable def colL : (Fin l → F) →ₗ[F] Wide d k l :=
  LinearMap.prod 0 (LinearMap.prod 0 (LinearMap.prod 0 (LinearMap.prod 0 (spreadX C b))))

noncomputable def whole : (Point d k × Side d l B) →ₗ[F] Wide d k l :=
  ((colQ P A u y L).coprod ((colT P C b).coprod (colX C b u))).coprod ((colO C).coprod ((colB B).coprod (colL C b)))

theorem whole_zero (q : Forms d k) (t : Covec d) (x : Vec k) (o : Coeffs d) (β : B) (c : Fin l → F) :
    whole P A C b u B y L ((q,t,x),(o,β,c)) = 0 ↔
      lawQ u q + lawMap d (fillTau C b t) + lawMap d (fill (C,1) o) = 0 ∧
      q + turnQ P A q + spreadX C b x = 0 ∧ t + moveForm P t + muX u x = 0 ∧
      comb y q + β.1 = 0 ∧ ∀ a, comb (L a) q + c a • lineForm C b = 0 := by
  have e : whole P A C b u B y L ((q,t,x),(o,β,c)) =
      (lawQ u q + lawMap d (fillTau C b t) + lawMap d (fill (C,1) o),(q + turnQ P A q + spreadX C b x,
        (t + moveForm P t + muX u x,(comb y q + β.1,fun a => comb (L a) q + c a • lineForm C b)))) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (funext fun a => ?_))))
    · change lawQ u q + (lawMap d (fillTau C b t) + 0) + (lawMap d (fill (C,1) o) + (0 + 0)) = _
      simp only [add_zero]
    · change q + turnQ P A q + (0 + spreadX C b x) + (0 + (0 + 0)) = _
      simp only [add_zero,zero_add]
    · change 0 + (t + moveForm P t + muX u x) + (0 + (0 + 0)) = _
      simp only [add_zero,zero_add]
    · change comb y q + (0 + 0) + (0 + (β.1 + 0)) = _
      simp only [add_zero,zero_add]
    · change comb (L a) q + (0 + 0) + (0 + (0 + c a • lineForm C b)) = _
      simp only [add_zero,zero_add]
  rw [e]
  simp only [Prod.mk_eq_zero]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => funext_iff

theorem neg_same {V : Type} [AddCommGroup V] [Module F V] {a b : V} (h : a + b = 0) : a = b := by
  have h1 := eq_neg_of_add_eq_zero_left h
  have h2 : -b = b := by
    rw [neg_eq_iff_add_eq_zero,← two_smul F b,show (2:F) = 0 from two_eq,zero_smul]
  rw [h1,h2]

theorem add_same {V : Type} [AddCommGroup V] [Module F V] (a : V) : a + a = 0 := by
  rw [← two_smul F a,show (2:F) = 0 from two_eq,zero_smul]

theorem mem_kernel (z : Point d k) : Meets P A C b u B y L z ↔
    z ∈ (LinearMap.ker (whole P A C b u B y L)).map (LinearMap.fst F _ _) := by
  obtain ⟨q,t,x⟩ := z
  constructor
  · rintro ⟨⟨h1,h2,o,h3⟩,h4,h5⟩
    choose c hc using fun a => Submodule.mem_span_singleton.mp (h5 a)
    refine ⟨((q,t,x),(o,⟨_,h4⟩,c)),(whole_zero P A C b u B y L q t x o _ c).mpr ⟨h3,h1,h2,add_same _,fun a => ?_⟩,rfl⟩
    rw [hc]; exact add_same _
  · rintro ⟨⟨⟨q',t',x'⟩,⟨o,β,c⟩⟩,h,e⟩
    replace e : (q',t',x') = (q,t,x) := e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    obtain ⟨h1,h2,h3,h4,h5⟩ := (whole_zero P A C b u B y L q' t' x' o β c).mp h
    exact ⟨⟨h2,h3,o,h1⟩,neg_same h4 ▸ β.2,fun a => Submodule.mem_span_singleton.mpr ⟨c a,(neg_same (h5 a)).symm⟩⟩

variable {C b} in
theorem kernel_dim (hQ : lineForm C b ≠ 0) :
    Module.finrank F ((LinearMap.ker (whole P A C b u B y L)).map (LinearMap.fst F _ _)) +
      Module.finrank F (LinearMap.range (lineLinear C)) + Module.finrank F (LinearMap.range (whole P A C b u B y L)) =
    k * Module.finrank F (Coeffs d) + (d + k) + (Module.finrank F (Coeffs d) + (Module.finrank F B + l)) := by
  have h1 := kernel_ranks (X := Point d k) (Y := Side d l B) (Z := Wide d k l) (whole P A C b u B y L)
  have h2 : Module.finrank F ((LinearMap.ker (whole P A C b u B y L)).comap (LinearMap.inr F _ _)) =
      Module.finrank F (LinearMap.range (lineLinear C)) := by
    let f : LinearMap.range (lineLinear C) →ₗ[F] (LinearMap.ker (whole P A C b u B y L)).comap (LinearMap.inr F _ _) :=
      LinearMap.codRestrict _ ((LinearMap.inl F (Coeffs d) (B × (Fin l → F))).comp (Submodule.subtype _)) (fun o => by
        change whole P A C b u B y L ((0,0,0),(o.1,0,0)) = 0
        refine (whole_zero P A C b u B y L 0 0 0 o.1 0 0).mpr ⟨?_,?_,?_,?_,fun a => ?_⟩
        · rw [map_zero,map_zero,map_zero,zero_add,zero_add]; exact (free_middle C o.1).mpr o.2
        · rw [map_zero,map_zero]; simp
        · rw [map_zero,map_zero]; simp
        · rw [map_zero]; exact add_zero _
        · rw [map_zero,zero_add]; exact zero_smul _ _)
    refine (LinearEquiv.ofBijective f ⟨?_,?_⟩).finrank_eq.symm
    · intro a c h
      exact Subtype.ext (congrArg (fun z => z.1.1) h)
    · rintro ⟨⟨o,β,c⟩,h⟩
      obtain ⟨e1,_,_,e4,e5⟩ := (whole_zero P A C b u B y L 0 0 0 o β c).mp h
      rw [map_zero,map_zero,map_zero,zero_add,zero_add] at e1
      rw [map_zero,zero_add] at e4
      obtain rfl : β = 0 := Subtype.ext e4
      obtain rfl : c = 0 := funext fun a => by
        have := e5 a
        rw [map_zero,zero_add] at this
        exact (smul_eq_zero.mp this).resolve_right hQ
      exact ⟨⟨o,(free_middle C o).mp e1⟩,rfl⟩
  have h3 : Module.finrank F (Point d k) = k * Module.finrank F (Coeffs d) + (d + k) := by
    rw [Module.finrank_prod,Module.finrank_prod,Subspace.dual_finrank_eq,Module.finrank_fin_fun,Module.finrank_fin_fun,
      Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have h4 : Module.finrank F (Side d l B) = Module.finrank F (Coeffs d) + (Module.finrank F B + l) := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_fin_fun]
  rw [h2,h3,h4] at h1
  exact h1

variable {C b} in
theorem meets_card (hQ : lineForm C b ≠ 0) : Nat.card {z // Meets P A C b u B y L z} =
    2 ^ (k * Module.finrank F (Coeffs d) + (d + k) + (Module.finrank F (Coeffs d) + (Module.finrank F B + l)) -
      Module.finrank F (LinearMap.range (whole P A C b u B y L)) - Module.finrank F (LinearMap.range (lineLinear C))) := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (mem_kernel P A C b u B y L))]
  rw [Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod]
  congr 1
  have := kernel_dim P A u B y L hQ
  omega

end Gruppen2048.Chain.Many
