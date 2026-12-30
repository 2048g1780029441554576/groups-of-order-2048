module

public import Gruppen2048.CubicSmallWindow

/-! Block the surjection test and the projected shear computation
together, using the same consecutive assignments in both. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Packed

open Pairing Wide

variable {a k q n r h t z : ℕ} {xs ys : List (List ℕ)}

def masks (n q k a : ℕ) :=
  List.ofFn fun j : Fin q => cell n k (freeze k a (j.val+2))

def offset (k a : ℕ) (xs : List (List ℕ)) :=
  xs.map fun x i => applyBits x (2^k*a+i)

theorem offset_packed (hx : Fits q r xs) (hr : r ≤ n) :
    xs.map (mix (masks n q k a)) = (offset k a xs).map (pack n (2^k)) := by
  let ms := (bits q).map fun f i => f (2^k*a+i)
  have he : masks n q k a = ms.map (pack n (2^k)) := by
    simp only [masks,ms,bits,List.map_ofFn,Function.comp_def]
    refine congrArg List.ofFn (funext fun j => ?_)
    rw [cell_eq _ _ _ (freeze_lt _ _ _)]
    exact pack_congr fun _ hi => at_freeze _ hi
  rw [offset,he]
  conv_rhs => rw [List.map_map]
  refine List.map_congr_left fun x h => ?_
  have hb : ∀ f ∈ ms, ∀ y ∈ x, ∀ i < 2^k, f i * y < 2^r := by
    intro f hf y hy i _
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
    have := (hx x h).2 y hy
    change ((2^k*a+i).testBit j.val).toNat * y < 2^r
    cases (2^k*a+i).testBit j.val <;> simp [this]
  rw [(mix_eq ms x hr hb).1]
  apply pack_congr
  intro i _
  simp only [ms,List.map_map,Function.comp_def]
  exact bit_mix _ (hx x h).1 _

theorem offset_lt (hx : Fits q r xs) (hr : r ≤ n) :
    ∀ f ∈ offset k a xs, ∀ i < 2^k, f i < 2^n := by
  intro f hf i _
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp hf
  exact (applyBits_lt (hx x h).2 _).trans_le (Nat.pow_le_pow_right (by decide) hr)

def testPoint (r h : ℕ) (xs ys : List (List ℕ)) (i : ℕ) :=
  if boundedRank h (ys.map fun c => applyBits c i) = h then
    linearValue r (xs.map fun c => applyBits c i) else 0

def testBlock (n q k a r h t : ℕ) (xs ys : List (List ℕ)) :=
  filtered n (2^k) r (t-h) (xs.map (mix (masks n q k a))) (ys.map (mix (masks n q k a)))

theorem testBlock_eq (hr : r ≤ n) (ht : h ≤ t)
    (hx : xs.length < n) (hy : ys.length = t) (hn : t < n)
    (hb : Fits q r xs) (hc : Fits q h ys) (hs : 2^k * 2^xs.length < base n - 1)
    (hv : testBlock n q k a r h t xs ys = z) :
    Span (window (testPoint r h xs ys) k) a 1 z := by
  have hl : (offset k a ys).length = t := (List.length_map _).trans hy
  have hm : (offset k a xs).length = xs.length := List.length_map _
  rw [testBlock,offset_packed hb hr,offset_packed hc (ht.trans hn.le),
    filtered_eq (offset k a xs) (offset k a ys) hr (hm.trans_lt hx) (hl.trans_lt hn)
      ((Nat.sub_le _ _).trans_lt hn) (offset_lt hb (le_refl _)) (offset_lt hc (ht.trans hn.le))
      (by rw [hm];exact hs)] at hv
  apply Span.one
  rw [← hv,window]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hh : ∀ y ∈ (offset k a ys).map (fun f => f i), y < 2^h := by
    intro y h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact offset_lt hc (le_refl _) f hf i (Finset.mem_range.mp hi)
  have he := full_rank ht _ ((List.length_map _).trans hl) hh
  simp only [atCount,he]
  simp only [testPoint,offset,List.map_map,Function.comp_def]

theorem test_finish (hr : r ≤ n) (ht : h ≤ t) (hx : xs.length < n)
    (hy : ys.length = t) (hn : t < n) (hb : Fits q r xs) (hc : Fits q h ys)
    (hs : 2^q * 2^xs.length < base n - 1) (hk : k ≤ q)
    (hu : Span (window (testPoint r h xs ys) k) 0 (2^(q-k)) z) :
    evaluate n q r h t xs ys = z :=
  (evaluate_eq xs ys hr ht hx hy hn hb hc hs).trans (whole hk hu)

#print axioms testBlock_eq
#print axioms test_finish

end Gruppen2048.Binary.Third.Small.Packed
