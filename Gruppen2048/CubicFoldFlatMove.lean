module

public import Gruppen2048.CubicFoldCover
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel

/-! Gleichdimensionale Unterräume des Dualraums lassen sich durch einen
Basiswechsel des Grundraums ineinander überführen. Zusätzlich kann dabei
ein Vektor außerhalb des ersten Unterraums auf einen beliebig
vorgegebenen Vektor außerhalb des zweiten Unterraums gelegt werden.

Der Beweis verläuft in drei Schritten: Fortsetzung über Komplemente,
Korrektur durch eine Scherung, Rückführung auf `pullForm` durch Dualität. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Flat

section General

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Komplementäre Unterräume zerlegen den Raum als direktes Produkt. -/
theorem exists_split {U C : Submodule K V} (hC : IsCompl U C) :
    ∃ s : (U × C) ≃ₗ[K] V, ∀ p : U × C, s p = (p.1 : V) + (p.2 : V) := by
  have hinj : Function.Injective (U.subtype.coprod C.subtype) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    intro p hp
    have hp' : (p.1 : V) + (p.2 : V) = 0 := hp
    have h1 : (p.1 : V) = -(p.2 : V) := eq_neg_of_add_eq_zero_left hp'
    have hmem : (p.1 : V) ∈ C := by
      rw [h1]
      exact C.neg_mem p.2.2
    have hz : (p.1 : V) = 0 :=
      Submodule.disjoint_def.1 hC.disjoint _ p.1.2 hmem
    have hz2 : (p.2 : V) = 0 := by
      rw [hz, zero_add] at hp'
      exact hp'
    exact Prod.ext (Subtype.ext hz) (Subtype.ext hz2)
  have hsurj : Function.Surjective (U.subtype.coprod C.subtype) := by
    intro v
    have hv : v ∈ U ⊔ C := by
      rw [hC.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.1 hv
    exact ⟨(⟨u, hu⟩, ⟨c, hc⟩), huc⟩
  exact ⟨LinearEquiv.ofBijective (U.subtype.coprod C.subtype) ⟨hinj, hsurj⟩,
    fun _ => rfl⟩

/-- Zwei lineare Isomorphismen wirken komponentenweise auf dem Produkt. -/
theorem exists_pair {A B A' B' : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
    (e : A ≃ₗ[K] A') (f : B ≃ₗ[K] B') :
    ∃ g : (A × B) ≃ₗ[K] (A' × B'), ∀ p : A × B, g p = (e p.1, f p.2) :=
  ⟨{ toFun := fun p => (e p.1, f p.2)
     map_add' := fun p q => Prod.ext (map_add e p.1 q.1) (map_add f p.2 q.2)
     map_smul' := fun c p => Prod.ext (map_smul e c p.1) (map_smul f c p.2)
     invFun := fun p => (e.symm p.1, f.symm p.2)
     left_inv := fun p =>
       Prod.ext (e.symm_apply_apply p.1) (f.symm_apply_apply p.2)
     right_inv := fun p =>
       Prod.ext (e.apply_symm_apply p.1) (f.apply_symm_apply p.2) },
    fun _ => rfl⟩

/-- Eine Summe liegt genau dann im ersten Summanden, wenn der Anteil im
Komplement verschwindet. -/
theorem split_mem_iff {U C : Submodule K V} (hC : IsCompl U C) (u : U) (c : C) :
    (u : V) + (c : V) ∈ U ↔ c = 0 := by
  constructor
  · intro h
    have hc : (c : V) ∈ U := by
      have h' := U.sub_mem h u.2
      rwa [add_sub_cancel_left] at h'
    exact Subtype.ext (Submodule.disjoint_def.1 hC.disjoint _ hc c.2)
  · intro h
    rw [h]
    simp

/-- Unterräume gleicher Dimension werden durch einen Automorphismus des
ganzen Raums aufeinander abgebildet. -/
theorem exists_equiv_of_finrank_eq [FiniteDimensional K V] {U W : Submodule K V}
    (h : Module.finrank K U = Module.finrank K W) :
    ∃ E : V ≃ₗ[K] V, ∀ v : V, v ∈ U ↔ E v ∈ W := by
  have hexU : ∃ C : Submodule K V, IsCompl U C := by
    exact Submodule.exists_isCompl U
  have hexW : ∃ D : Submodule K V, IsCompl W D := by
    exact Submodule.exists_isCompl W
  obtain ⟨C, hC⟩ := hexU
  obtain ⟨D, hD⟩ := hexW
  obtain ⟨s, hs⟩ := exists_split hC
  obtain ⟨t, ht⟩ := exists_split hD
  have hUC : Module.finrank K U + Module.finrank K C = Module.finrank K V := by
    exact Submodule.finrank_add_eq_of_isCompl hC
  have hWD : Module.finrank K W + Module.finrank K D = Module.finrank K V := by
    exact Submodule.finrank_add_eq_of_isCompl hD
  have hCD : Module.finrank K C = Module.finrank K D := by omega
  have e : U ≃ₗ[K] W := LinearEquiv.ofFinrankEq U W h
  have f : C ≃ₗ[K] D := LinearEquiv.ofFinrankEq C D hCD
  obtain ⟨g, hg⟩ := exists_pair e f
  refine ⟨s.symm.trans (g.trans t), fun v => ?_⟩
  obtain ⟨p, rfl⟩ := s.surjective v
  have hE : (s.symm.trans (g.trans t)) (s p)
      = ((e p.1 : W) : V) + ((f p.2 : D) : V) := by
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.trans_apply]
    exact (congrArg (fun q => t q) (hg p)).trans (ht (e p.1, f p.2))
  rw [hE, hs, split_mem_iff hC, split_mem_iff hD]
  exact ⟨fun h0 => by rw [h0, map_zero],
    fun h0 => f.injective (by rw [h0, map_zero])⟩

/-- Ein Vektor außerhalb eines Unterraums wird durch eine Linearform
abgetrennt, die auf dem Unterraum verschwindet. -/
theorem exists_separating {W : Submodule K V} {z : V} (hz : z ∉ W) :
    ∃ φ : V →ₗ[K] K, (∀ w ∈ W, φ w = 0) ∧ φ z = 1 := by
  have hq : W.mkQ z ≠ 0 := fun h => hz ((Submodule.Quotient.mk_eq_zero W).1 h)
  have hker : LinearMap.ker
      (LinearMap.toSpanSingleton K (V ⧸ W) (W.mkQ z)) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 ?_
    intro c hc
    have hc' : c • W.mkQ z = 0 := hc
    exact (smul_eq_zero.1 hc').resolve_right hq
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨g.comp W.mkQ, fun w hw => ?_, ?_⟩
  · have h0 : W.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero W).2 hw
    change g (W.mkQ w) = 0
    rw [h0, map_zero]
  · have h1 : g ((1 : K) • W.mkQ z) = 1 := LinearMap.congr_fun hg (1 : K)
    change g (W.mkQ z) = 1
    rwa [one_smul] at h1

/-- Die Scherung längs eines Vektors im Kern einer Linearform ist ein
Automorphismus. -/
theorem exists_shear {φ : V →ₗ[K] K} {u : V} (hu : φ u = 0) :
    ∃ T : V ≃ₗ[K] V, ∀ v : V, T v = v + φ v • u := by
  have hplus (v : V) : φ (v + φ v • u) = φ v := by
    rw [map_add, map_smul, hu, smul_zero, add_zero]
  have hminus (v : V) : φ (v - φ v • u) = φ v := by
    rw [map_sub, map_smul, hu, smul_zero, sub_zero]
  exact
    ⟨{ toFun := fun v => v + φ v • u
       map_add' := by
         intro v w
         simp only [map_add, add_smul]
         abel
       map_smul' := by
         intro c v
         simp only [map_smul, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]
       invFun := fun v => v - φ v • u
       left_inv := by
         intro v
         change (v + φ v • u) - φ (v + φ v • u) • u = v
         rw [hplus, add_sub_cancel_right]
       right_inv := by
         intro v
         change (v - φ v • u) + φ (v - φ v • u) • u = v
         rw [hminus, sub_add_cancel] },
      fun _ => rfl⟩

end General

section Binary

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Über dem Körper mit zwei Elementen gibt es für zwei Vektoren außerhalb
eines Unterraums eine gemeinsame abtrennende Linearform. -/
theorem exists_common_separating {W : Submodule F V} {z y : V}
    (hz : z ∉ W) (hy : y ∉ W) :
    ∃ φ : V →ₗ[F] F, (∀ w ∈ W, φ w = 0) ∧ φ z = 1 ∧ φ y = 1 := by
  obtain ⟨a, haW, haz⟩ := exists_separating hz
  obtain ⟨b, hbW, hby⟩ := exists_separating hy
  rcases scalar_cases (a y) with h0 | h1
  · rcases scalar_cases (b z) with k0 | k1
    · refine ⟨a + b, fun w hw => ?_, ?_, ?_⟩
      · rw [LinearMap.add_apply, haW w hw, hbW w hw, add_zero]
      · rw [LinearMap.add_apply, haz, k0, add_zero]
      · rw [LinearMap.add_apply, h0, hby, zero_add]
    · exact ⟨b, hbW, k1, hby⟩
  · exact ⟨a, haW, haz, h1⟩

/-- Der Stabilisator eines Unterraums wirkt transitiv auf den Vektoren
außerhalb dieses Unterraums. -/
theorem exists_stabilizer_move {W : Submodule F V} {z y : V}
    (hz : z ∉ W) (hy : y ∉ W) :
    ∃ T : V ≃ₗ[F] V, (∀ v : V, v ∈ W ↔ T v ∈ W) ∧ T z = y := by
  obtain ⟨φ, hφ, hφz, hφy⟩ := exists_common_separating hz hy
  have hu : φ (y - z) = 0 := by
    rw [map_sub, hφy, hφz, sub_self]
  obtain ⟨T, hT⟩ := exists_shear hu
  have hkey (v : V) : φ (T v) = φ v := by
    rw [hT, map_add, map_smul, hu, smul_zero, add_zero]
  have hfix (v : V) (hv : φ v = 0) : T v = v := by
    rw [hT, hv, zero_smul, add_zero]
  refine ⟨T, fun v => ⟨fun hv => ?_, fun hv => ?_⟩, ?_⟩
  · rw [hfix v (hφ v hv)]
    exact hv
  · have h0 : φ v = 0 := (hkey v).symm.trans (hφ _ hv)
    rwa [hfix v h0] at hv
  · rw [hT, hφz, one_smul]
    abel

end Binary

variable {d : ℕ}

/-- Jeder Automorphismus des Dualraums ist der Rückzug längs eines
Basiswechsels des Grundraums. -/
theorem exists_pullForm (E : Covec d ≃ₗ[F] Covec d) :
    ∃ P : First d, ∀ l : Covec d, pullForm P l = E l := by
  let Q : First d :=
    (Module.evalEquiv F (Vec d)).trans
      (E.dualMap.trans (Module.evalEquiv F (Vec d)).symm)
  have hQ (v : Vec d) (l : Covec d) : l (Q v) = (E l) v := by
    have hev : Module.evalEquiv F (Vec d) (Q v)
        = E.dualMap (Module.evalEquiv F (Vec d) v) :=
      LinearEquiv.apply_symm_apply _ _
    exact LinearMap.congr_fun hev l
  refine ⟨Q.symm, fun l => LinearMap.ext fun v => ?_⟩
  change l (Q.symm.symm v) = (E l) v
  rw [LinearEquiv.symm_symm]
  exact hQ v l

/-- Gleichdimensionale Unterräume des Dualraums sind unter dem dualen
Basiswechsel äquivalent. -/
theorem aligned_plain {U W : Submodule F (Covec d)}
    (h : Module.finrank F U = Module.finrank F W) :
    ∃ P : First d, ∀ l : Covec d, l ∈ U ↔ pullForm P l ∈ W := by
  obtain ⟨E, hE⟩ := exists_equiv_of_finrank_eq h
  obtain ⟨P, hP⟩ := exists_pullForm E
  refine ⟨P, fun l => ?_⟩
  rw [hP]
  exact hE l

/-- Fortsetzungslemma: Der Basiswechsel kann zusätzlich einen Vektor
außerhalb von `U` auf einen vorgegebenen Vektor außerhalb von `W` legen. -/
theorem aligned {U W : Submodule F (Covec d)}
    (h : Module.finrank F U = Module.finrank F W) {x y : Covec d}
    (hx : x ∉ U) (hy : y ∉ W) :
    ∃ P : First d, (∀ l : Covec d, l ∈ U ↔ pullForm P l ∈ W) ∧
      pullForm P x = y := by
  obtain ⟨E, hE⟩ := exists_equiv_of_finrank_eq h
  have hEx : E x ∉ W := fun hm => hx ((hE x).2 hm)
  obtain ⟨T, hT, hTx⟩ := exists_stabilizer_move hEx hy
  obtain ⟨P, hP⟩ := exists_pullForm (E.trans T)
  refine ⟨P, fun l => ?_, ?_⟩
  · rw [hP, LinearEquiv.trans_apply]
    exact (hE l).trans (hT (E l))
  · rw [hP, LinearEquiv.trans_apply]
    exact hTx

end Gruppen2048.Binary.Third.Pairing.Fold.Flat
