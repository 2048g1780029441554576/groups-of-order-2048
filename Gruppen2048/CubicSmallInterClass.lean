module

public import Gruppen2048.CubicSmallInterBatch
public import Gruppen2048.ExactTwo

/-! A class certificate can be split into independent pieces, one for
each conjugacy class on the last layer. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Inter

open Pairing Wide Wide.Three Support
open scoped Classical

variable {n t h q m d e w z : ℕ} {R : Ticket} {rs zs : List ℕ}
    {ps : Places} {bs : Fin q → ℕ} {xs : Fin (h*n) → ℕ}

def Partial (hp : GoodPlaces d n ps) (e t h : ℕ) (rs : List ℕ) (R : Ticket)
    (zs : List ℕ) (z : ℕ) : Prop :=
  ∀ [Fintype (Onto t h)] (s : Family d e), SolveRows hp s rs →
    ∀ (M : Setup s t R.codes (tabAt e t R.table)) (P : First d) (Y : First t),
      M.Good P Y → Encodes P R.move.pc → Encodes Y⁻¹ R.inverse →
      subtotal M.T P⁻¹ Y⁻¹ (Binary.decode h zs) = z

theorem checked (hp : GoodPlaces d n ps)
    (hz : matOk h zs = true) (hk : Kernel t h R.inverse zs bs)
    (hx : Projects m (constant e h n ps rs (transpose d R.move.pc) zs) xs)
    (hu : ∀ i, xs i < 2^m) (hm : m ≤ w) (ht : h ≤ t) (hn : t < w) (hl : d*e < w)
    (hw : 2^q * 2^(d*e) < Packed.base w - 1)
    (hv : compute w d e t h n m ps R.codes xs bs = z) :
    Partial hp e t h rs R zs z := by
  intro _ s hr M P Y hg hP hY
  exact (compute_eq M hp hr (Charts.inv_good M hg) (transpose_dual hP) hY
    (mat_ok hz) hx hu hk hm ht hn hl hw).symm.trans hv

theorem empty (hp : GoodPlaces d n ps) (hz : matOk h zs = true)
    (hk : Kernel t h R.inverse zs bs)
    (ht : h ≤ t) (hn : t < w) (hw : 2^q * 2^0 < Packed.base w - 1)
    (hv : Packed.evaluate w q 0 h t [] (cols t h bs) = 0) :
    Partial hp e t h rs R zs 0 := by
  intro _ s hr M P Y hg hP hY
  obtain ⟨B,hB⟩ := basis hY (mat_ok hz) hk
  rw [Packed.evaluate_eq [] (cols t h bs) (Nat.zero_le _) ht
    ((Nat.zero_le t).trans_lt hn) List.length_ofFn hn (by simp [Packed.Fits]) (cols_fit _ _ _) hw,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at hv
  apply Finset.sum_eq_zero
  intro p _
  unfold piece
  split
  next h =>
    let a : LinearMap.ker (gap Y⁻¹ (Binary.decode _ zs)) := ⟨p.val,(gap_iff _).mpr h⟩
    obtain ⟨v,hv'⟩ := B.surjective a
    obtain ⟨i,hi⟩ := (unpack_bijective q).surjective v
    change unpack q i.val = v at hi
    have hu : B (unpack q i.val) = a := by rw [hi,hv']
    have hb : Function.Surjective (B (unpack q i.val)).val := by rw [hu];exact p.property
    have he := hv i.val (Finset.mem_range.mpr i.isLt)
    rw [ite_eq_left ((onto_iff B hB i.val).mp hb)] at he
    change linearValue 0 [] = 0 at he
    exact absurd he (by decide +kernel)
  next => rfl

variable {a b c u v f : ℕ}

theorem complete3 (hp : GoodPlaces d n ps) (ht : R.ready d e t n ps rs = true)
    (ha : Partial hp e t 3 rs R [1,2,4] a) (hb : Partial hp e t 3 rs R [1,4,6] b)
    (hc : Partial hp e t 3 rs R [2,1,4] c) (hu : Partial hp e t 3 rs R [2,4,7] u)
    (hv : Partial hp e t 3 rs R [2,4,3] v) (hf : Partial hp e t 3 rs R [2,4,5] f)
    (hz : 1*a + (56*b + (21*c + (42*u + (24*v + (24*f + 0))))) = z * 168) :
    Verified hp e 3 rs R z := by
  intro s hr
  obtain ⟨M,P,Y,hg,hP,hY⟩ := R.realize hp hr ht
  let : Finite (Map t 3) := Module.finite_of_finite F
  let := Fintype.ofFinite (Onto t 3)
  let := finite_basis 3
  let := Fintype.ofFinite (First 3)
  refine ⟨⟨P,hg.parent⟩,hP,?_⟩
  rw [← parentScore_inv]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < frames 3 3 by decide +kernel)
  rw [← total M _ (Charts.inv_good M hg)]
  change (∑ Z : First 3, subtotal M.T P⁻¹ Y⁻¹ Z) = z * frames 3 3
  rw [reps3.sum_eq _ (conj M.T P⁻¹ Y⁻¹)]
  simp only [representatives,matrices3,weights3,List.zip,List.zipWith_cons_cons,
    List.zipWith_nil_left,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [ha s hr M P Y hg hP hY,hb s hr M P Y hg hP hY,hc s hr M P Y hg hP hY,
    hu s hr M P Y hg hP hY,hv s hr M P Y hg hP hY,hf s hr M P Y hg hP hY]
  exact hz

theorem complete2 (hp : GoodPlaces d n ps) (ht : R.ready d e t n ps rs = true)
    (ha : Partial hp e t 2 rs R [1,2] a) (hb : Partial hp e t 2 rs R [2,1] b)
    (hc : Partial hp e t 2 rs R [2,3] c)
    (hz : 1*a + (3*b + (2*c + 0)) = z * 6) : Verified hp e 2 rs R z := by
  intro s hr
  obtain ⟨M,P,Y,hg,hP,hY⟩ := R.realize hp hr ht
  let : Finite (Map t 2) := Module.finite_of_finite F
  let := Fintype.ofFinite (Onto t 2)
  let := finite_basis 2
  let := Fintype.ofFinite (First 2)
  refine ⟨⟨P,hg.parent⟩,hP,?_⟩
  rw [← parentScore_inv]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < frames 2 2 by decide +kernel)
  rw [← total M _ (Charts.inv_good M hg)]
  change (∑ Z : First 2, subtotal M.T P⁻¹ Y⁻¹ Z) = z * frames 2 2
  rw [reps2.sum_eq _ (conj M.T P⁻¹ Y⁻¹)]
  simp only [representatives,matrices2,weights2,List.zip,List.zipWith_cons_cons,
    List.zipWith_nil_left,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [ha s hr M P Y hg hP hY,hb s hr M P Y hg hP hY,hc s hr M P Y hg hP hY]
  exact hz

#print axioms checked
#print axioms empty
#print axioms complete3
#print axioms complete2

end Gruppen2048.Binary.Third.Small.Inter
