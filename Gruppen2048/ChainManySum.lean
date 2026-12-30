module

public import Gruppen2048.ChainManyMark

/-! # Die Fixpunktzahl als Summe über Schlüssel und feste μ -/

@[expose] public section

namespace Gruppen2048.Chain.Many

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold Gruppen2048.Chain.Cell

variable {d k : ℕ} (P : First d) (A : First k)

/-- Der Beitrag eines Paares (P,A). -/
noncomputable def part : ℕ := Nat.card (Σ z : Vec k × F, MulAction.fixedBy (Classes d k) (P,(⟨A,z.1,z.2⟩ : Turn k)))

theorem part_conj (A B : First k) (h : IsConj A B) : part P A = part P B := by
  obtain ⟨S,rfl⟩ := isConj_iff.mp h
  let g : First d × Turn k := (1,⟨S,0,0⟩)
  let e : Vec k × F ≃ Vec k × F := S.toEquiv.prodCongr (Equiv.refl F)
  refine Nat.card_congr (Equiv.sigmaCongr e fun z => ?_)
  refine Equiv.subtypeEquiv (MulAction.toPerm g) fun v => ?_
  change (P,(⟨A,z.1,z.2⟩ : Turn k)) • v = v ↔ (P,(⟨S*A*S⁻¹,S z.1,z.2⟩ : Turn k)) • (g • v) = g • v
  have h1 : ((P,(⟨S*A*S⁻¹,S z.1,z.2⟩ : Turn k)) : First d × Turn k) * g = g * (P,(⟨A,z.1,z.2⟩ : Turn k)) := by
    refine Prod.ext ((mul_one P).trans (one_mul P).symm) (Turn.ext ?_ ?_ ?_)
    · change S*A*S⁻¹*S = S*A
      rw [inv_mul_cancel_right]
    · change (S*A*S⁻¹) 0 + S z.1 = S z.1 + 0
      rw [map_zero,zero_add,add_zero]
    · change z.2 + 0 = 0 + z.2
      rw [zero_add,add_zero]
  rw [← mul_smul,h1,mul_smul]
  exact (MulAction.toPerm g).injective.eq_iff.symm

theorem turn_size : Nat.card (Turn k) = frames k k * (2^k*2) := by
  have := Binary.finite_basis k
  let e : Turn k ≃ BasisChange k × (Vec k × F) :=
    { toFun := fun t => (t.A,t.x,t.s)
      invFun := fun z => ⟨z.1,z.2.1,z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_prod,Binary.basis_count,Nat.card_zmod,Nat.card_fun,Nat.card_zmod,Nat.card_fin]

theorem contribution_parts [Fintype (BasisChange k)] : contribution k P = ∑ A : BasisChange k, part P A := by
  have h : ∑ A : BasisChange k, part P A =
      Nat.card (Σ A : BasisChange k, Σ z : Vec k × F, MulAction.fixedBy (Classes d k) (P,(⟨A,z.1,z.2⟩ : Turn k))) :=
    (Nat.card_sigma).symm
  rw [h]
  exact Nat.card_congr
    { toFun := fun z => ⟨z.1.A,(z.1.x,z.1.s),z.2⟩
      invFun := fun z => ⟨⟨z.1,z.2.1.1,z.2.1.2⟩,z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem contribution_classes {ys : List (First k × ℕ)} (hy : ClassList ys) :
    contribution k P = (ys.map fun y => y.2 * part P y.1).sum := by
  have := Binary.finite_basis k
  let _ : Fintype (BasisChange k) := Fintype.ofFinite _
  rw [contribution_parts,hy.sum_eq _ (part_conj P)]

/-! ## Rahmen -/

abbrev Root := {f : Cell.Frame P // f.u = 0}
abbrev Labels := {u : Fin k → Covec d // MuFixed P A u}

variable {P A}
abbrev Whole (f : Root P) (u : Labels P A) := {z : Point d k // Solves P A f.1.C f.1.b u.1 z ∧
  ∀ y, comb y z.1 ∈ Submodule.span F {lineForm f.1.C f.1.b} → y = 0}
variable (P A)

noncomputable def load (u : Fin k → Covec d) (C : Covec d) (q : Forms d k) : ℕ :=
  2 ^ Module.finrank F (Coeffs d ⧸ (ground P C u ⊔ LinearMap.range (combAt q)))

theorem lawFill {C b : Covec d} {u : Fin k → Covec d} {z : Point d k} (h : Solves P A C b u z) :
    ∃ o, lawQ u z.1 + lawMap d (fillTau C b z.2.1) + lawMap d (fill (C,1) o) = 0 := h.2.2

theorem line_nonzero {C b : Covec d} : lineForm C b ≠ 0 ↔ b ≠ 0 ∧ b ≠ C := by
  constructor
  · intro h
    exact ⟨fun e => h (by rw [e]; exact lineMap_zero C),fun e => h (by rw [e]; exact lineMap_self C)⟩
  · rintro ⟨h0,h1⟩; exact lineForm_ne_zero C b h0 h1

theorem part_sum [Fintype (Root P)] [Fintype (Labels P A)] [∀ (f : Root P) (u : Labels P A), Fintype (Whole f u)] :
    part P A = ∑ f : Root P, ∑ u : Labels P A, ∑ z : Whole f u, load P u.1 f.1.C z.1.1 := by
  classical
  let _ : ∀ g : First d × Turn k, Fintype (FixedMark g) := fun g => Fintype.ofFinite _
  rw [part,Nat.card_sigma]
  simp only [fixed_sum]
  simp only [← Fintype.sum_sigma']
  let f : (Σ f : Root P, Σ u : Labels P A, Whole f u) → Σ t : Vec k × F, FixedMark (P,(⟨A,t.1,t.2⟩ : Turn k)) := fun z =>
    ⟨(z.2.2.1.2.2,z.1.1.s),mark z.1.1.C z.1.1.b z.2.1.1 z.2.2.1.2.1 z.2.2.1.1,
      (mark_good _ _ _ _ _).mpr ⟨line_nonzero.mpr ⟨z.1.1.nz,z.1.1.ne⟩,z.2.2.2.1.2.2,z.2.2.2.2⟩,
      (mark_fixed _ _ _ _ _ _ _ _ _).mpr ⟨z.1.1.hC,z.1.1.hb,z.2.1.2,z.2.2.2.1.2.1,z.2.2.2.1.1⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨F0,h0⟩,⟨u,hu⟩,⟨⟨q,t,x⟩,h1⟩⟩ ⟨⟨F1,h0'⟩,⟨u',hu'⟩,⟨⟨q',t',x'⟩,h1'⟩⟩ h
      have a1 := congrArg Sigma.fst h
      have a2 : mark F0.C F0.b u t q = mark F1.C F1.b u' t' q' :=
        congrArg (fun z : Σ t : Vec k × F, FixedMark (P,(⟨A,t.1,t.2⟩ : Turn k)) => z.2.1) h
      have b1 : x = x' := congrArg Prod.fst a1
      have b2 : F0.s = F1.s := congrArg Prod.snd a1
      have b4 : F0.C = F1.C := congrArg Mark.C a2
      have b5 : F0.b = F1.b := congrArg Mark.b a2
      have b6 : t = t' := congrArg Mark.tau a2
      have b7 : u = u' := funext fun j => LinearMap.ext fun v => by
        have := LinearMap.congr_fun (LinearMap.congr_fun (congrArg Mark.mu a2) v) (unit j)
        change muX u (unit j) v = muX u' (unit j) v at this
        rwa [muX_unit,muX_unit] at this
      have b8 : q = q' := funext fun j => Third.diag_injective (funext fun v => toField_inj (by
        exact congrFun (congrFun (congrArg Mark.q a2) v) j))
      obtain rfl := Cell.Frame.ext' P b4 b5 (h0.trans h0'.symm) b2
      subst b1 b6 b7 b8; rfl
    · rintro ⟨⟨x,s⟩,M,hg,hm⟩
      obtain ⟨C,b,u,t,q,rfl⟩ := exists_mark M hg.quad
      obtain ⟨g1,g2,g3⟩ := (mark_good _ _ _ _ _).mp hg
      obtain ⟨k1,k2,k3,k4,k5⟩ := (mark_fixed _ _ _ _ _ _ _ _ _).mp hm
      obtain ⟨n1,n2⟩ := line_nonzero.mp g1
      exact ⟨⟨⟨⟨C,b,0,s,n1,n2,k1,rfl,k2⟩,rfl⟩,⟨u,k3⟩,⟨(q,t,x),⟨k5,k4,g2⟩,g3⟩⟩,rfl⟩
  refine (Fintype.sum_bijective f hf _ _ fun z => ?_).symm
  change 2 ^ _ = 2 ^ _
  rw [mark_slack]

/-! ## Gewicht und Unabhängigkeit -/

theorem load_twist (u : Fin k → Covec d) (C : Covec d) (q : Forms d k) :
    2^k * load P u C q = 2 ^ Module.finrank F (Coeffs d ⧸ ground P C u) * Nat.card {y : Vec k // comb y q ∈ ground P C u} := by
  let B := ground P C u
  let f : Vec k →ₗ[F] Coeffs d ⧸ B := B.mkQ.comp (combAt q)
  have h1 : Nat.card {y : Vec k // comb y q ∈ B} = 2 ^ Module.finrank F (LinearMap.ker f) := by
    have h0 : Nat.card (LinearMap.ker f) = 2 ^ Module.finrank F (LinearMap.ker f) := by
      rw [Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod]
    rw [← h0]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y => (B.ker_mkQ ▸ Iff.rfl : comb y q ∈ B ↔ combAt q y ∈ B).trans
      (by rw [LinearMap.mem_ker]; exact (Submodule.Quotient.mk_eq_zero B).symm))
  have h2 := f.finrank_range_add_finrank_ker
  have h3 : LinearMap.range f = (LinearMap.range (combAt q)).map B.mkQ := LinearMap.range_comp _ _
  have h4 := (Submodule.quotientQuotientEquivQuotientSup B (LinearMap.range (combAt q))).finrank_eq
  have h5 := (LinearMap.range f).finrank_quotient_add_finrank
  rw [← h3] at h4
  rw [Module.finrank_fin_fun] at h2
  change 2^k * 2 ^ Module.finrank F (Coeffs d ⧸ (B ⊔ LinearMap.range (combAt q))) = 2 ^ Module.finrank F (Coeffs d ⧸ B) * _
  rw [h1,← h4,← pow_add,← pow_add]
  congr 1
  omega

/-- Der duale Wechsel auf Koeffizienten. -/
def star (y : Vec k) : Vec k := fun j => ∑ i, y i * A (unit j) i

/-- Vorzeichenliste, die den Nullraum unter den stabilen Räumen herausfiltert. -/
def rows (L : List ℕ) : Fin L.length → Vec k := fun a => unpack k L[a.val]

open Classical in
def Sieve (ls : List (List ℕ × ℤ)) : Prop := ∀ D : Submodule F (Vec k), (∀ y ∈ D, star A y ∈ D) →
  (ls.map fun p => if ∀ a, rows p.1 a ∈ D then p.2 else 0).sum = if D = ⊥ then 1 else 0

theorem comb_star (y : Vec k) (q : Forms d k) : changeCoeffs P 1 (comb (star A y) q) = comb y (turnQ P A q) := by
  have e : ∀ i, turnQ P A q i = changeCoeffs P 1 (∑ j, A (unit j) i • q j) := fun i => by
    rw [← comb_apply (fun j => A (unit j) i)]; rfl
  rw [comb_apply,comb_apply]
  simp only [e,map_sum,map_smul,star,Finset.sum_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← smul_smul]

theorem line_fixed {C b : Covec d} {s : F} (hC : pullForm P C = C) (hb : pullForm P b = b + s • C) :
    changeCoeffs P 1 (lineForm C b) = lineForm C b := by
  refine Third.diag_injective (funext fun v => toField_inj ?_)
  rw [Mark.diag_change,lineForm_diag,lineForm_diag,toField_from,toField_from]
  have e1 : b (P.symm v) = b v + s * C v := LinearMap.congr_fun hb v
  have e2 : C (P.symm v) = C v := LinearMap.congr_fun hC v
  rw [e1,e2]
  clear e1 e2 hb
  generalize b v = p; generalize C v = q
  revert p q s; decide

theorem comb_spread (C b : Covec d) (y x : Vec k) : comb y (spreadX C b x) = (∑ j, y j * x j) • lineForm C b := by
  rw [comb_apply,Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [← smul_smul]; rfl

theorem star_stable {C b : Covec d} {u : Fin k → Covec d} (hf : changeCoeffs P 1 (lineForm C b) = lineForm C b)
    {z : Point d k} (hz : Solves P A C b u z) {y : Vec k} (hy : comb y z.1 ∈ Submodule.span F {lineForm C b}) :
    comb (star A y) z.1 ∈ Submodule.span F {lineForm C b} := by
  have h1 := congrArg (comb y) hz.1
  rw [map_add,map_add,map_zero,comb_spread,← comb_star] at h1
  have h2 : changeCoeffs P 1 (comb (star A y) z.1) ∈ Submodule.span F {lineForm C b} := by
    have h3 : changeCoeffs P 1 (comb (star A y) z.1) = comb y z.1 + (∑ j, y j * z.2.2 j) • lineForm C b := by
      refine (neg_same (a := changeCoeffs P 1 (comb (star A y) z.1)) ?_)
      rw [← h1]; abel
    rw [h3]
    exact Submodule.add_mem _ hy (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h2
  refine Submodule.mem_span_singleton.mpr ⟨a,Third.diag_injective (funext fun v => ?_)⟩
  have h4 := congrArg (fun c => diag c (P v)) ha
  rw [← hf,← map_smul] at h4
  change diag (changeCoeffs P 1 _) (P v) = diag (changeCoeffs P 1 _) (P v) at h4
  rwa [Mark.diag_change,Mark.diag_change,P.symm_apply_apply] at h4

/-- Der Wert zu festen (C,b,μ), mit 2^k multipliziert. -/
noncomputable def worth (ls : List (List ℕ × ℤ)) (C b : Covec d) (u : Fin k → Covec d) : ℤ :=
  2 ^ Module.finrank F (Coeffs d ⧸ ground P C u) * ∑ y : Vec k,
    (ls.map fun p => p.2 * (Nat.card {z // Meets P A C b u (ground P C u) y (rows p.1) z} : ℤ)).sum

theorem point_finite : Finite (Point d k) := inferInstance

variable {P A} in
theorem whole_sum {ls : List (List ℕ × ℤ)} (hs : Sieve A ls) (f : Root P) (u : Labels P A) [Fintype (Whole f u)] :
    ((2^k * ∑ z : Whole f u, load P u.1 f.1.C z.1.1 : ℕ) : ℤ) = worth P A ls f.1.C f.1.b u.1 := by
  classical
  have := point_finite (d := d) (k := k)
  let _ : Fintype (Point d k) := Fintype.ofFinite _
  let B := ground P f.1.C u.1
  let S : Point d k → Prop := Solves P A f.1.C f.1.b u.1
  let N : Submodule F (Coeffs d) := Submodule.span F {lineForm f.1.C f.1.b}
  let Dz : Point d k → Submodule F (Vec k) := fun z => N.comap (combAt z.1)
  have hf := line_fixed P f.1.hC f.1.hb
  have hp : ∀ z, (∀ y, comb y z.1 ∈ N → y = 0) ↔ Dz z = ⊥ := fun z => (Submodule.eq_bot_iff (Dz z)).symm
  have h1 : ((2^k * ∑ z : Whole f u, load P u.1 f.1.C z.1.1 : ℕ) : ℤ) =
      ∑ z : Point d k, if S z then (2 ^ Module.finrank F (Coeffs d ⧸ B) : ℤ) *
        ((∑ y : Vec k, if comb y z.1 ∈ B then 1 else 0) * (if Dz z = ⊥ then 1 else 0)) else 0 := by
    rw [Finset.mul_sum]
    simp only [load_twist]
    rw [Nat.cast_sum]
    have h2 : ∀ z : Point d k, (Nat.card {y : Vec k // comb y z.1 ∈ B} : ℤ) = ∑ y : Vec k, if comb y z.1 ∈ B then 1 else 0 := by
      intro z
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
      push_cast; rfl
    let w : Point d k → ℤ := fun z => (2 ^ Module.finrank F (Coeffs d ⧸ B) : ℤ) * (Nat.card {y : Vec k // comb y z.1 ∈ B} : ℤ)
    have h3 : ∑ z : Whole f u, w z.1 = ∑ z ∈ Finset.univ.filter (fun z : Point d k => S z ∧ ∀ y, comb y z.1 ∈ N → y = 0), w z :=
      (Finset.sum_subtype _ (fun z => by simp only [Finset.mem_filter,Finset.mem_univ,true_and]; rfl) w).symm
    refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) (h3.trans ?_)
    · push_cast; rfl
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      change (if S z ∧ _ then _ * _ else _) = _
      rw [h2]
      by_cases a1 : S z
      · by_cases a2 : Dz z = ⊥
        · rw [ite_eq_left ⟨a1,(hp z).mpr a2⟩,ite_eq_left a1,ite_eq_left a2,mul_one]
        · rw [ite_eq_right (fun h => a2 ((hp z).mp h.2)),ite_eq_left a1,ite_eq_right a2,mul_zero,mul_zero]
      · rw [ite_eq_right (fun h => a1 h.1),ite_eq_right a1]
  rw [h1,worth,Finset.mul_sum]
  have h4 : ∀ z, S z → (if Dz z = ⊥ then (1:ℤ) else 0) = (ls.map fun p => if ∀ a, comb (rows p.1 a) z.1 ∈ N then p.2 else 0).sum := by
    intro z hz
    rw [← hs (Dz z) fun y hy => star_stable P A hf hz hy]; rfl
  have h5 : ∀ (y : Vec k) (p : List ℕ × ℤ), p.2 * (Nat.card {z // Meets P A f.1.C f.1.b u.1 B y (rows p.1) z} : ℤ) =
      ∑ z : Point d k, if S z then (if comb y z.1 ∈ B then (if ∀ a, comb (rows p.1 a) z.1 ∈ N then p.2 else 0) else 0) else 0 := by
    intro y p
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Nat.cast_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : Meets P A f.1.C f.1.b u.1 B y (rows p.1) z
    · rw [ite_eq_left h,ite_eq_left h.1,ite_eq_left h.2.1,ite_eq_left h.2.2,Nat.cast_one,mul_one]
    · rw [ite_eq_right h,Nat.cast_zero,mul_zero]
      by_cases a1 : S z
      · rw [ite_eq_left a1]
        by_cases a2 : comb y z.1 ∈ B
        · rw [ite_eq_left a2,ite_eq_right (fun a3 => h ⟨a1,a2,a3⟩)]
        · rw [ite_eq_right a2]
      · rw [ite_eq_right a1]
  have h6 : ∀ (ms : List (List ℕ × ℤ)) (y : Vec k), (ms.map fun p => p.2 * (Nat.card {z // Meets P A f.1.C f.1.b u.1 B y (rows p.1) z} : ℤ)).sum =
      ∑ z : Point d k, if S z then (if comb y z.1 ∈ B then (ms.map fun p => if ∀ a, comb (rows p.1 a) z.1 ∈ N then p.2 else 0).sum else 0) else 0 := by
    intro ms y
    induction ms with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons,List.sum_cons,ih,h5,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [List.map_cons,List.sum_cons]
      split_ifs <;> simp
  refine Eq.trans ?_ (Finset.sum_congr rfl fun y _ => congrArg (fun t => (2:ℤ) ^ Module.finrank F (Coeffs d ⧸ B) * t) (h6 ls y)).symm
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases a1 : S z
  · simp only [ite_eq_left a1]
    rw [h4 z a1,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases a2 : comb y z.1 ∈ B
    · rw [ite_eq_left a2,ite_eq_left a2,one_mul]
    · rw [ite_eq_right a2,ite_eq_right a2,zero_mul]
  · simp only [ite_eq_right a1,mul_zero,Finset.sum_const_zero]

theorem worth_line (ls : List (List ℕ × ℤ)) {C b b' : Covec d} (u : Fin k → Covec d) (h : lineForm C b = lineForm C b') :
    worth P A ls C b u = worth P A ls C b' u := by
  have h1 : spreadX (k := k) C b = spreadX C b' := by unfold spreadX; rw [h]
  have h2 : ∀ t, fillTau C b t = fillTau C b' t := fun t => by
    change fill (t,0) (lineForm C b) = fill (t,0) (lineForm C b'); rw [h]
  have h3 : ∀ {l : ℕ} (B : Submodule F (Coeffs d)) (y : Vec k) (L : Fin l → Vec k) z,
      Meets P A C b u B y L z ↔ Meets P A C b' u B y L z := by
    intro l B y L z
    unfold Meets Solves
    rw [h1,h2,h]
  unfold worth
  simp only [h3]

/-- Schlüssel und Schalter geben genau die Rahmen. -/
theorem root_bijective : Function.Bijective (fun z : LineKey P × F => (⟨toFrame P (z.1,⟨0,rfl⟩,z.2),rfl⟩ : Root P)) := by
  constructor
  · intro a b h
    have := (toFrame_bijective P).1 (congrArg Subtype.val h)
    exact Prod.ext (congrArg (fun z : LineKey P × Fixed P × F => z.1) this) (congrArg (fun z : LineKey P × Fixed P × F => z.2.2) this)
  · rintro ⟨f,hf⟩
    obtain ⟨⟨a,⟨u,hu⟩,e⟩,h⟩ := (toFrame_bijective P).2 f
    have h1 : u = 0 := (congrArg Cell.Frame.u h).trans hf
    subst h1
    exact ⟨(a,e),Subtype.ext h⟩

theorem part_keys {ls : List (List ℕ × ℤ)} (hs : Sieve A ls) [Fintype (LineKey P)] [Fintype (Labels P A)] :
    ((2^k * part P A : ℕ) : ℤ) = 2 * ∑ a : LineKey P, ∑ u : Labels P A, worth P A ls a.l a.b u.1 := by
  classical
  have := point_finite (d := d) (k := k)
  let _ : Fintype (Root P) := Fintype.ofFinite _
  let _ : ∀ (f : Root P) (u : Labels P A), Fintype (Whole f u) := fun f u => Fintype.ofFinite _
  have h0 : 2^k * part P A = ∑ f : Root P, ∑ u : Labels P A, ∑ z : Whole f u, 2^k * load P u.1 f.1.C z.1.1 := by
    rw [part_sum]
    simp only [Finset.mul_sum]
  rw [h0,Nat.cast_sum]
  have h1 : ∀ f : Root P, ((∑ u : Labels P A, ∑ z : Whole f u, 2^k * load P u.1 f.1.C z.1.1 : ℕ) : ℤ) =
      ∑ u : Labels P A, worth P A ls f.1.C f.1.b u.1 := by
    intro f
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [← whole_sum hs f u,Finset.mul_sum]
  simp only [h1]
  have h2 : ∑ f : Root P, ∑ u : Labels P A, worth P A ls f.1.C f.1.b u.1 =
      ∑ z : LineKey P × F, ∑ u : Labels P A, worth P A ls z.1.l z.1.b u.1 :=
    (Fintype.sum_bijective _ (root_bijective P) _ _ fun z =>
      Finset.sum_congr rfl fun u _ => (worth_line P A ls u.1 (line_shift z.1.l z.1.b z.2)).symm).symm
  rw [h2,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,← Finset.mul_sum,nsmul_eq_mul]
  push_cast; rfl

end Gruppen2048.Chain.Many
