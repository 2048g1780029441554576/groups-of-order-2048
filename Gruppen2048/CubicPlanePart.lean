module

public import Gruppen2048.CubicPlaneMass
public import Gruppen2048.CubicCoeffWords
public import Gruppen2048.CubicSupportWords

/-! Die Bedingungen einer Trägerebene sind die Summe der beiden
Bedingungsräume zu ihren Erzeugern. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

open Pairing

variable {d m : ℕ} {P : First d} {ps : Places} {gs : List ℕ}

def supportAt (p : Target d) (r : Covec d) : Coeffs d :=
  productCol p.1 r - p.2 • productCol r r

theorem support_linear (p q : Target d) (a b : F) (r : Covec d) :
    supportAt (a • p + b • q) r = a • supportAt p r + b • supportAt q r := by
  simp only [supportAt,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,productCol_add,
    productCol_smul,add_smul,smul_eq_mul,smul_sub,smul_smul]
  abel

theorem restrict_pair (P : First d) (p q : Target d) :
    planeRestrictions P (Submodule.span F ({p,q} : Set (Target d))) =
      LinearMap.range ((changeCoeffs P 1 : Coeffs d →ₗ[F] Coeffs d) - LinearMap.id) ⊔
      (Submodule.span F (Set.range (supportAt p)) ⊔ Submodule.span F (Set.range (supportAt q))) := by
  unfold planeRestrictions
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨u,hu,r,rfl⟩
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hu
    change supportAt _ r ∈ _
    rw [support_linear]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r)))
  · rw [sup_le_iff,Submodule.span_le,Submodule.span_le]
    constructor
    · rintro _ ⟨r,rfl⟩
      exact Submodule.subset_span ⟨p,planeBasis_mem_left _ _,r,rfl⟩
    · rintro _ ⟨r,rfl⟩
      exact Submodule.subset_span ⟨q,planeBasis_mem_right _ _,r,rfl⟩

theorem support_zero (l : Covec d) : supportAt (l,0) = productCol l := by
  funext r
  simp only [supportAt,zero_smul,sub_zero]

theorem support_one (l : Covec d) : supportAt (l,1) = lineForm l := by
  funext r
  simp only [supportAt,one_smul,lineForm_eq_sub]

def weightBits (m : ℕ) (ps : Places) (gs a b : List ℕ) : ℕ :=
  2 ^ (m - boundedRank m (deltaWords m (coeffWords ps gs) ++ (a ++ b)))

theorem weightBits_eq (hp : GoodPlaces d m ps) (hg : DualColumns P gs)
    (l g : Covec d) (s : F) {a b : List ℕ}
    (ha : Submodule.span F (vectors (coeffCodec hp) a) = Submodule.span F (Set.range (supportAt (l,s))))
    (hb : Submodule.span F (vectors (coeffCodec hp) b) = Submodule.span F (Set.range (supportAt (g,s)))) :
    weightBits m ps gs a b = mass P s l g := by
  let N := planeRestrictions P (Submodule.span F ({(l,s),(g,s)} : Set (Target d)))
  have hv := (coeffCodec hp).finrank_eq.trans (Interval.finrank_vec_frames m)
  have hn := Subspace.finrank_add_finrank_dualAnnihilator_eq N
  have he : Submodule.span F (vectors (coeffCodec hp)
      (deltaWords m (coeffWords ps gs) ++ (a ++ b))) = N := by
    rw [vectors_append,vectors_append,Submodule.span_union,Submodule.span_union,ha,hb,
      deltaWords_span (coeffWords_ok hp hg)]
    exact (restrict_pair P (l,s) (g,s)).symm
  unfold weightBits
  rw [vectors_rank (coeffCodec hp),he,← hv,← hn,Nat.add_sub_cancel_left]
  rfl

theorem weightBits_mixed (hp : GoodPlaces d m ps) (hg : DualColumns P gs) (l g : Covec d) :
    weightBits m ps gs (supportWords d ps (covecCode l)) (supportWords d ps (covecCode g)) =
      mass P 1 l g := by
  apply weightBits_eq hp hg
  · rw [support_one,supportWords_span hp]
  · rw [support_one,supportWords_span hp]

end Gruppen2048.Binary.Third.Plane
