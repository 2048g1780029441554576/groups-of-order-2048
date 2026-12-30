module

public import Gruppen2048.QuarticFlatJointRelateWeight
public import Gruppen2048.QuarticFlatJointRelateMarks

/-! The label count is a class function in the radical action. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

theorem labels_equal (hc : ∀ x, C' (P x) = C x) (hg : ∀ x, C (g x) = C x)
    (hp : ∀ x, g (P x) = P (g x)) (hb : ∀ z, K' (B z) = B (K z))
    (hx : ∀ q, advance P q ∈ X'.val ↔ q ∈ X.val) :
    labels g C X K = labels g C' X' K' := by
  refine tally_equiv (labelChange hc hg hp hb) _ _ fun m => ?_
  exact Related.equal ⟨changeMark_match P B C m.val,hp,hb,hc,hx⟩

theorem advance_one (q : Coeffs d) : advance 1 q = q := by
  apply Scalar.ext
  exact fun x => advance_value 1 q x

theorem labels_conj (hg : ∀ x, C (g x) = C x) (X : Floor d r)
    (K K' : BasisChange k) (h : IsConj K K') : labels g C X K = labels g C X K' := by
  obtain ⟨B,rfl⟩ := isConj_iff.mp h
  refine labels_equal (P := 1) (B := B) (fun _ => rfl) hg (fun _ => rfl) ?_
    (fun q => by rw [advance_one])
  intro z
  change B (K (B.symm (B z))) = _
  rw [B.symm_apply_apply]

theorem labels_table (hg : ∀ x, C (g x) = C x) (X : Floor d r)
    {ms : List (List ℕ)} {ws : List ℕ}
    (hr : ClassList (representatives k ms ws)) (hm : ∀ a ∈ ms, GoodMatrix k a)
    (f : List ℕ → ℕ) (h : ∀ (K : BasisChange k) a, a ∈ ms → Encodes (Code.dual K) a →
      labels g C X K = f a) :
    tally (fun K : BasisChange k => labels g C X K) =
      ((ms.zip ws).map (fun p => p.2 * f p.1)).sum := by
  let L (a : BasisChange k) := labels g C X ((Code.contra k).symm a)
  have he (a b) (h : IsConj a b) : L a = L b := by
    obtain ⟨c,rfl⟩ := isConj_iff.mp h
    apply labels_conj hg
    apply isConj_iff.mpr
    exact ⟨(Code.contra k).symm c,by rw [map_mul,map_mul,map_inv]⟩
  let := Fintype.ofFinite (BasisChange k)
  rw [tally_equiv (Code.contra k).toEquiv _ L (fun a => by
    change _ = labels g C X ((Code.contra k).symm ((Code.contra k) a))
    rw [MulEquiv.symm_apply_apply]),tally,hr.sum_eq L he,representatives,List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun p hp => ?_
  have hi := (List.of_mem_zip hp).1
  exact congrArg (p.2 * ·) (h _ _ hi (encodes_dual (Code.dual_columns (decode_encodes (hm _ hi)))))

set_option Elab.async false in
#print axioms labels_table

end Gruppen2048.Binary.Fourth.Flat.Joint
