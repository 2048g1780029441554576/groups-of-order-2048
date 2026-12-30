module

public import Gruppen2048.CubicSmallTint

/-! Refine the point colors by the weighted supports passing through a point. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Tint

open Pairing Wide Support Witness

variable {d n e : ℕ} {ps : Places} {s t : Family d e}

def weights (d e : ℕ) (r : Row) :=
  (List.range (2^e)).map fun a =>
    let w := applyBits r.words a
    (w, ((List.range (2^d)).map fun x => if w.testBit x then shadeOf r.colors x else 0).sum ^ 4)

def atPoint (ws : List (ℕ × ℕ)) (x : ℕ) :=
  ((ws.map fun z => if z.1.testBit x then z.2 else 0).sum % 34359738366) +
    if x = 0 then 2^35 else 0

def ink (d e : ℕ) (r : Row) :=
  let ws := weights d e r
  ((List.range (2^d)).map fun x => atPoint ws x * (2^36)^x).sum

noncomputable def localMass (s : Family d e) (u : Vec d) : ℕ :=
  (∑ a : Vec e, if formMap e a (quad s u) = 1 then
    (∑ x : Vec d, if formMap e a (quad s x) = 1 then shade s x else 0)^4 else 0) % 34359738366 +
    if u = 0 then 2^35 else 0

theorem local_move {Q : First e} {P : First d}
    (hq : ∀ x, Q (quad s x) = quad t (P x)) (u : Vec d) :
    localMass s u = localMass t (P u) := by
  let R := ((dual e).trans Q.symm.dualMap).trans (dual e).symm
  have hr (a : Vec e) (x : Vec e) : formMap e (R.toEquiv a) (Q x) = formMap e a x := by
    change dual e ((dual e).symm (Q.symm.dualMap (dual e a))) (Q x) = dual e a x
    rw [LinearEquiv.apply_symm_apply]
    change dual e a (Q.symm (Q x)) = _
    rw [LinearEquiv.symm_apply_apply]
  simp only [localMass,map_eq_zero_iff P P.injective]
  apply congrArg (fun z : ℕ => z % 34359738366 + if u = 0 then 2^35 else 0)
  rw [← R.toEquiv.sum_comp (fun a =>
    if formMap e a (quad t (P u)) = 1 then
      (∑ x : Vec d, if formMap e a (quad t x) = 1 then shade t x else 0)^4 else 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hq,hr]
  split
  · apply congrArg (· ^ 4)
    rw [← P.toEquiv.sum_comp (fun x =>
      if formMap e (R.toEquiv a) (quad t x) = 1 then shade t x else 0)]
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = if formMap e (R.toEquiv a) (quad t (P x)) = 1 then shade t (P x) else 0
    rw [← hq,hr,shade_move hq]
  · rfl

theorem ink_eq (hp : GoodPlaces d n ps) (hd : d ≤ 6) {r : Row}
    (hr : SolveRows hp s r.rs) (hc : basic d n e (tables d ps) r = true)
    {u : ℕ} (hu : u < 2^d) :
    shadeOf (ink d e r) u = localMass s (unpack d u) := by
  have hb (x : ℕ) : atPoint (weights d e r) x + 1 < 2^36 := by
    unfold atPoint
    have := Nat.mod_lt (((weights d e r).map fun z => if z.1.testBit x then z.2 else 0).sum)
      (by decide : 0 < 34359738366)
    split <;> omega
  have h0 : unpack d u = 0 ↔ u = 0 := by
    rw [← unpack_zero d]
    exact ⟨unpack_inj hu (Nat.two_pow_pos _),congrArg _⟩
  rw [shadeOf,ink,← sum_range_list,Nat.shiftRight_eq_div_pow,pow_mul,digits_get _ hb _ _ hu,
    atPoint,localMass]
  simp only [h0]
  simp only [basic,Bool.and_eq_true,Nat.beq_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl,_⟩,_⟩,h1⟩,h2⟩,_⟩,_⟩,_⟩,_⟩ := hc
  have hw := sameList_eq h2
  have len : r.words.length = e := by rw [← hw,List.length_map,hl]
  simp only [tables] at h1 hw
  have ht (a x : ℕ) (hx : x < 2^d) :
      formMap e (unpack e a) (quad s (unpack d x)) = 1 ↔ (applyBits r.words a).testBit x := by
    have he := (Cross.paint_matches hp hd hr x hx).2.2
    change unpack e (valueOf (r.rs.map _) x) = _ at he
    rw [hw] at he
    rw [← he,dot len a x hx]
    cases h : (applyBits r.words a).testBit x <;> simp [unpack,h]
  rw [unpack_sum,weights,List.map_map]
  apply congrArg (fun z : ℕ => z % 34359738366 + if u = 0 then 2^35 else 0)
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  simp only [Function.comp_apply,ht a u hu]
  split
  · apply congrArg (· ^ 4)
    rw [unpack_sum]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    simp only [ht a x (List.mem_range.mp hx),← h1,code_shade hp hr hd (List.mem_range.mp hx)]
  · rfl

#print axioms ink_eq
#print axioms local_move

end Gruppen2048.Binary.Third.Small.Tint
