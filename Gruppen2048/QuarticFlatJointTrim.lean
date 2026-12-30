module

public import Gruppen2048.QuarticFlatJointRelateMarks

/-! The canonical extension of a mark vanishes on one chosen transverse vector. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

variable {w : Vec d}

def Clean (w : Vec d) (M : Marks d k) := ∀ z, (M z).1 w = 0

noncomputable def trimMap (C : Covec d) (w : Vec d) : Third.Target d →ₗ[F] Third.Target d :=
  LinearMap.id - (rowEvalForm w).smulRight (C,0)

noncomputable abbrev trim (C : Covec d) (w : Vec d) (M : Marks d k) := (trimMap C w).comp M

theorem trim_val (C : Covec d) (w : Vec d) (M : Marks d k) (z x) :
    (trim C w M z).1 x = (M z).1 x - (M z).1 w * C x := rfl

theorem trim_bit (C : Covec d) (w : Vec d) (M : Marks d k) (z) :
    (trim C w M z).2 = (M z).2 := by
  change (M z).2 - _ * (0 : F) = _
  rw [mul_zero,sub_zero]

theorem trim_clean (hw : C w = 1) (M : Marks d k) : Clean w (trim C w M) := by
  intro z
  rw [trim_val,hw,mul_one,sub_self]

theorem trim_match (C : Covec d) (w : Vec d) (M : Marks d k) :
    Match 1 1 C M (trim C w M) := by
  refine ⟨trim_bit C w M,fun x hx z => ?_⟩
  change (trim C w M z).1 x = _
  rw [trim_val,hx,mul_zero,sub_zero]

theorem trim_stable (hg : ∀ x, C (g x) = C x) (hm : MarkMove g C M K) (w : Vec d) :
    MarkMove g C (trim C w M) K :=
  (trim_match C w M).stable (fun _ => rfl) hg (fun _ => rfl) (fun _ => rfl) hm

theorem mark_ext (hw : C w = 1) (hs : ∀ z, (M z).2 = (M' z).2)
    (hx : ∀ x, C x = 0 → ∀ z, (M z).1 x = (M' z).1 x)
    (hv : ∀ z, (M z).1 w = (M' z).1 w) : M = M' := by
  refine LinearMap.ext fun z => Prod.ext (LinearMap.ext fun x => ?_) (hs z)
  have he := hx (x + C x • w) (by
    rw [map_add,map_smul,hw,smul_eq_mul,mul_one,tensor_add_self]) z
  simp only [map_add,map_smul,hv] at he
  exact add_right_cancel he

theorem trim_eq (hw : C w = 1) (h : Clean w M) : trim C w M = M :=
  mark_ext hw (trim_bit C w M) (trim_match C w M).mark
    (fun z => (trim_clean hw M z).trans (h z).symm)

noncomputable def roll (C : Covec d) (w : Vec d) (g : BasisChange d) (K : BasisChange k) :
    Marks d k →ₗ[F] Marks d k where
  toFun M := trim C w (changeMark g K M)
  map_add' M N := by rw [map_add]; exact LinearMap.comp_add _ _ _
  map_smul' t M := by rw [map_smul]; exact LinearMap.comp_smul _ _ _

theorem roll_match (hg : ∀ x, C (P x) = C x) (B : BasisChange k) (w : Vec d) (M : Marks d k) :
    Match P B C M (roll C w P B M) := by
  change Match P B C M (trim C w (changeMark P B M))
  refine ⟨fun z => ?_,fun x hx z => ?_⟩
  · rw [trim_bit,(changeMark_match P B C M).square]
  rw [trim_val,hg,hx,mul_zero,sub_zero,(changeMark_match P B C M).mark x hx]

theorem roll_iff (hw : C w = 1) (hg : ∀ x, C (g x) = C x) :
    roll C w g K M = M ↔ Clean w M ∧ MarkMove g C M K := by
  have he := roll_match hg K w M
  constructor
  · intro h
    rw [h] at he
    exact ⟨h ▸ (show Clean w (roll C w g K M) from trim_clean hw _),he.square,he.mark⟩
  rintro ⟨hu,hm⟩
  apply mark_ext hw
  · intro z
    obtain ⟨z,rfl⟩ := K.surjective z
    rw [he.square,hm.1]
  · intro x hx z
    obtain ⟨x,rfl⟩ := g.surjective x
    obtain ⟨z,rfl⟩ := K.surjective z
    rw [hg] at hx
    rw [he.mark x hx,hm.2 x hx]
  exact fun z => (trim_clean hw (changeMark g K M) z).trans (hu z).symm

end Gruppen2048.Binary.Fourth.Flat.Joint
