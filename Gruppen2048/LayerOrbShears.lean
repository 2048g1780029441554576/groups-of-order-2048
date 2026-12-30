module

public import Gruppen2048.LayerOrbDiagonal

/-! Kontrolliere die Gleichung X t + c Y = Y a + z B auf den
Einheitsvektoren. Hier dürfen t und z beide vom Einselement abweichen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Wide Third.Support Third.Pairing

variable {r n : ℕ} {us : List Mat} {H : Subgroup (First (r+n))} {f : First (r+n) → ℕ}

def cell (n x i : ℕ) := (x >>> (n*i)) % 2^n
def rect (r n x : ℕ) := (List.range r).map (cell n x)

theorem lower_apply (x w : ℕ) :
    lowerOf r n x (unpack r w) = unpack n (applyBits (rect r n x) w) := by
  rw [unpack_applyBits (n := r) (by simp [rect])]
  conv_lhs => rw [← vec_units (unpack r w),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Three.lowerOf_apply,rect,map_bang _ (by simp),
    show (List.range r)[i.val]! = i.val by simp]
  rfl

structure Move where
  src : ℕ
  top : Mat
  bot : Mat
  y : ℕ

abbrev Move.Valid (r n : ℕ) (us : List Mat) (as cs ws : Mat) (b : ℕ) (m : Move) :=
  m.top ∈ us ∧ GoodMatrix n m.bot ∧ comp as m.top = comp m.top as ∧
  comp cs m.bot = comp m.bot cs ∧
  ∀ i : Fin r, (applyBits (rect r n (applyBits ws m.src)) m.top[i.val]! ^^^
    applyBits cs (cell n m.y i.val)) =
    (applyBits (rect r n m.y) as[i.val]! ^^^ applyBits m.bot (cell n b i.val))

variable {as cs ws : Mat} {b : ℕ} {m : Move}

theorem Move.eq (h : Front (r := r) (n := n) H us) (hf : Invariant H f)
    (hu : ∀ u ∈ us, GoodMatrix r u)
    (ha : GoodMatrix r as) (hc : GoodMatrix n cs) (hm : m.Valid r n us as cs ws b) :
    f (block (Three.coords r n) (mat r as) (mat n cs) (lowerOf r n (applyBits ws m.src))) =
    f (block (Three.coords r n) (mat r as) (mat n cs) (lowerOf r n b)) := by
  obtain ⟨ht,hz,h1,h2,h3⟩ := hm
  have he := enc (hu _ ht)
  refine hf _ _ _ (h.mem ht (mat n m.bot) (lowerOf r n m.y)) (block_change ?_ ?_ ?_)
  · apply encodes_eq (comp_ok (enc ha) he)
    rw [h1]
    exact comp_ok he (enc ha)
  · apply encodes_eq (comp_ok (enc hc) (enc hz))
    rw [h2]
    exact comp_ok (enc hz) (enc hc)
  · apply lift_hom_ext
    intro i
    simp only [← Interval.unit_single_id,LinearMap.add_apply,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,he.2.2,(enc ha).2.2,Three.lowerOf_apply,lower_apply,
      ← (enc hc).apply,← (enc hz).apply,← unpack_xor]
    exact congrArg (unpack n) (h3 i)

theorem lower_average (h : Front (r := r) (n := n) H us) (hf : Invariant H f)
    (ha : GoodMatrix r as) (hc : GoodMatrix n cs)
    (hl : ws.length ≤ r*n) (hr : boundedRank (r*n) (ws ++ shiftWords r n as cs) = r*n) :
    subtotal f (mat r as) (mat n cs) = 2^(r*n-ws.length) *
      ((List.range (2^ws.length)).map (fun i =>
        f (block (Three.coords r n) (mat r as) (mat n cs) (lowerOf r n (applyBits ws i))))).sum := by
  let := Fintype.ofFinite (Wide.Lower r n)
  let a := mat r as
  let c := mat n cs
  let F' (b : Wide.Lower r n) := f (block (Three.coords r n) a c b)
  have he (b) (v) (hv : v ∈ LinearMap.range (shifts a c)) : F' (b+v) = F' b := by
    obtain ⟨y,rfl⟩ := hv
    refine hf _ _ _ (h.one 1 y) (block_change (by simp) (by simp) ?_)
    change (b + (c.toLinearMap.comp y + y.comp a.toLinearMap)) + c.toLinearMap.comp y =
      y.comp a.toLinearMap + b
    have h0 : c.toLinearMap.comp y + c.toLinearMap.comp y = 0 := by
      exact LinearMap.ext fun x => twice _
    rw [add_assoc,add_comm (c.toLinearMap.comp y),add_assoc,h0,add_zero,add_comm]
  have hw := average_words (lowerCodec r n) F' (LinearMap.range (shifts a c))
    he ws _ (shiftWords_le (enc ha) (enc hc)) hr
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos ws.length)
  rw [mul_comm _ (subtotal ..),← mul_assoc,← pow_add,Nat.add_sub_of_le hl]
  exact hw

#print axioms Move.eq
#print axioms lower_average

end Gruppen2048.Binary.Fourth.Layer.Orb
