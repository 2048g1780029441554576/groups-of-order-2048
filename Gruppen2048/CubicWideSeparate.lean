module

public import Gruppen2048.CubicWideEight

/-! The quadratic map has a distinguished fibre over zero. Its cubic
moment there and quadratic moments elsewhere give a basis invariant. Together with the solution dimension it separates the
eight planes without having to enumerate their stabilizers. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Pairing

variable {d m e : ℕ} {ps : Places} {s t : Family d e} {rs : List ℕ}

def hits (s : Family d e) (y : Vec e) : ℕ :=
  ∑ x : Vec d, if quad s x = y then 1 else 0

def collisions (s : Family d e) : ℕ := ∑ y : Vec e, (hits s y)^(if y = 0 then 3 else 2 : ℕ)

theorem collisions_eq (P : First d) (he : movedSpace P (middleSpace s) = middleSpace t) :
    collisions s = collisions t := by
  obtain ⟨Q,hq⟩ := (middle_match_iff _ _ _).mp he
  unfold collisions
  rw [← Q.toEquiv.sum_comp (fun y => (hits t y)^(if y = 0 then 3 else 2 : ℕ))]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h0 : Q.toEquiv y = 0 ↔ y = 0 := map_eq_zero_iff Q Q.injective
  simp only [h0]
  apply congrArg (· ^ (if y = 0 then 3 else 2 : ℕ))
  unfold hits
  rw [← P.toEquiv.sum_comp (fun x => if quad t x = Q.toEquiv y then 1 else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (if quad s x = y then 1 else 0) = if quad t (P x) = Q y then 1 else 0
  simp only [← hq,Q.injective.eq_iff]

def evalTable (d : ℕ) (ps : Places) : List ℕ :=
  ps.map fun p => pack (fun x : ℕ => x.testBit p.1 && x.testBit p.2) (List.range (2^d))

def evalWord (d : ℕ) (ps : Places) (rs : List ℕ) (x : ℕ) : ℕ :=
  pack (fun r => (applyBits (evalTable d ps) r).testBit x) rs

def collisionCount (d : ℕ) (ps : Places) (rs : List ℕ) : ℕ :=
  ((List.range (2^rs.length)).map fun y =>
    (((List.range (2^d)).map fun x => if evalWord d ps rs x = y then 1 else 0).sum)^(if y = 0 then 3 else 2 : ℕ)).sum

theorem evalWord_eq (hp : GoodPlaces d m ps) (hr : SolveRows hp s rs) {x : ℕ}
    (hx : x < 2^d) : unpack e (evalWord d ps rs x) = quad s (unpack d x) := by
  funext k
  have he : unpack e (evalWord d ps rs x) k =
      unpack (2^d) (applyBits (evalTable d ps) rs[k.val]!) ⟨x,hx⟩ := by
    rw [evalWord,unpack,pack_bit _ (hr.1.symm ▸ k.isLt : k.val < rs.length)]
    rfl
  rw [he,unpack_applyBits (n := m) (by rw [evalTable,List.length_map,hp.1]),
    Finset.sum_apply]
  change _ = (cross s (unpack d x) (unpack d x)) k
  rw [cross,Finset.sum_apply,← (placesEquiv hp).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,hr.2 k p,evalTable,map_bang _ (hp.1.symm ▸ p.isLt),
    places_get hp p,unpack,pack_bit _ (by rw [List.length_range]; exact hx)]
  have heq : (List.range (2^d))[x]! = x := by
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem
      (by rw [List.length_range]; exact hx),Option.getD_some,List.getElem_range]
  rw [heq,Pi.smul_apply,smul_eq_mul,mul_comm]
  exact congrArg (· * _) (bitField_and _ _)

theorem collisions_compute (hp : GoodPlaces d m ps) (hr : SolveRows hp s rs) :
    collisions s = collisionCount d ps rs := by
  rw [collisions,unpack_sum,collisionCount,hr.1]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  have h0 : unpack e y = 0 ↔ y = 0 := by
    rw [← unpack_zero e]
    exact ⟨unpack_inj (List.mem_range.mp hy) (Nat.two_pow_pos _),congrArg _⟩
  simp only [h0]
  apply congrArg (· ^ (if y = 0 then 3 else 2 : ℕ))
  rw [hits,unpack_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have hb : evalWord d ps rs x < 2^e := by
    rw [← hr.1]
    exact pack_bound _ _
  have he : quad s (unpack d x) = unpack e y ↔ evalWord d ps rs x = y := by
    rw [← evalWord_eq hp hr (List.mem_range.mp hx)]
    exact ⟨unpack_inj hb (List.mem_range.mp hy),congrArg _⟩
  simp only [he]

def signature (d : ℕ) (ps : Places) (tb : List (List ℕ)) (r : List ℕ) : ℕ × ℕ :=
  (solveDim d tb r,collisionCount d ps r)

theorem signature_eq (hp : GoodPlaces d m ps) {u v : List ℕ} (hu : SolveRows hp s u)
    (hv : SolveRows hp t v) (P : First d) (he : movedSpace P (middleSpace s) = middleSpace t) :
    signature d ps (solveTable d ps) u = signature d ps (solveTable d ps) v := by
  rw [signature,signature,← solve_finrank_dim hp hu,← solve_finrank_dim hp hv,
      ← collisions_compute hp hu,← collisions_compute hp hv,
      collisions_eq P he,solve_finrank_middle P he]

def Separated (d : ℕ) (ps : Places) (tb rs : List (List ℕ)) : Prop :=
  ∀ u ∈ rs, ∀ v ∈ rs, signature d ps tb u = signature d ps tb v → u = v

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem separated7 : Separated 7 places7 (solveTable 7 places7) planes7 := by
  rw [solveTable7_eq]
  unfold Separated
  decide +kernel

theorem separated6 : Separated 6 places6 (solveTable 6 places6) [[1,2],[2,4]] := by
  rw [solveTable6_eq]
  unfold Separated
  decide +kernel

theorem unique7 (A : Datum 7 2 2) :
    ∃! r, r ∈ planes7 ∧ ∃ P : First 7, movedSpace P (middleSpace A.s) =
      Submodule.span F (vectors (coeffCodec places_good7) r) := by
  obtain ⟨u,hu,P,hP⟩ := eight A
  refine ⟨u,⟨hu,P,hP⟩,?_⟩
  rintro v ⟨hv,Q,hQ⟩
  obtain ⟨s,hs⟩ := rows_exists places_good7 (cover7.2.2.2 u hu)
  obtain ⟨t,ht⟩ := rows_exists places_good7 (cover7.2.2.2 v hv)
  refine separated7 v hv u hu (signature_eq places_good7 ht hs (P*Q⁻¹) ?_)
  rw [rows_middle places_good7 ht,rows_middle places_good7 hs,← hP,← hQ,← movedSpace_mul,
    mul_assoc,inv_mul_cancel,mul_one]

#print axioms unique7

end Gruppen2048.Binary.Third.Wide
