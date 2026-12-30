module

public import Gruppen2048.CubicSmallFilter

/-! Feed the two parallel rank tests with linear functions of the bits
of a single parameter word. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Packed

open Pairing Wide

def bits (q : ℕ) := List.ofFn fun j : Fin q => fun i : ℕ => (i.testBit j.val).toNat
def stripes (n q : ℕ) := List.ofFn fun j : Fin q => stripe n q j.val

variable {q n r h t : ℕ}

theorem bit_mix (xs : List ℕ) (hl : xs.length = q) (i : ℕ) :
    mix ((bits q).map fun f => f i) xs = applyBits xs i := by
  induction xs generalizing q i with
  | nil => subst q; simp [bits,mix,applyBits]
  | cons x xs ih =>
    subst q
    rw [List.length_cons,bits,List.map_ofFn,List.ofFn_succ,mix,applyBits]
    have he : List.ofFn (fun j : Fin xs.length => (i.testBit j.succ.val).toNat) =
        (bits xs.length).map (fun f => f (i >>> 1)) := by
      simp [bits,List.map_ofFn,Function.comp_def,Nat.testBit_shiftRight,add_comm]
    simp only [Function.comp_apply,Fin.val_zero]
    rw [he,ih rfl]
    cases i.testBit 0 <;> simp

def Fits (q r : ℕ) (xs : List (List ℕ)) : Prop :=
  ∀ x ∈ xs, x.length = q ∧ ∀ y ∈ x, y < 2^r

instance (q r : ℕ) (xs : List (List ℕ)) : Decidable (Fits q r xs) := by
  unfold Fits
  infer_instance

def forms (xs : List (List ℕ)) := xs.map applyBits

theorem packed_mix (xs : List (List ℕ)) (hx : Fits q r xs) (hr : r ≤ n) :
    xs.map (mix (stripes n q)) = (forms xs).map (pack n (2^q)) := by
  have he : stripes n q = (bits q).map (pack n (2^q)) := by
    rw [stripes,bits,List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => stripe_eq n j.isLt)
  rw [forms,List.map_map,he]
  refine List.map_congr_left fun x h => ?_
  have hb : ∀ f ∈ bits q, ∀ y ∈ x, ∀ i < 2^q, f i * y < 2^r := by
    intro f hf y hy i _
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    have := (hx x h).2 y hy
    change (i.testBit j.val).toNat * y < 2^r
    cases i.testBit j.val <;> simp [this]
  rw [(mix_eq (bits q) x hr hb).1]
  exact pack_congr fun i _ => bit_mix _ (hx x h).1 i

theorem forms_lt {xs : List (List ℕ)} (hx : Fits q r xs) (hr : r ≤ n) :
    ∀ f ∈ forms xs, ∀ i < 2^q, f i < 2^n := by
  intro f hf i _
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp hf
  exact (applyBits_lt (hx x h).2 i).trans_le (Nat.pow_le_pow_right (by decide) hr)

def evaluate (n q r h t : ℕ) (xs ys : List (List ℕ)) :=
  filtered n (2^q) r (t-h) (xs.map (mix (stripes n q))) (ys.map (mix (stripes n q)))

theorem evaluate_eq (xs ys : List (List ℕ)) (hr : r ≤ n) (ht : h ≤ t)
    (hx : xs.length < n) (hy : ys.length = t) (hn : t < n)
    (hb : Fits q r xs) (hc : Fits q h ys) (hs : 2^q * 2^xs.length < base n - 1) :
    evaluate n q r h t xs ys =
      ∑ i ∈ Finset.range (2^q), if boundedRank h (ys.map fun c => applyBits c i) = h then
        linearValue r (xs.map fun c => applyBits c i) else 0 := by
  have hl : (forms ys).length = t := (List.length_map _).trans hy
  have hm : (forms xs).length = xs.length := List.length_map _
  rw [evaluate,packed_mix xs hb hr,packed_mix ys hc (ht.trans hn.le),
    filtered_eq (forms xs) (forms ys) hr (hm.trans_lt hx) (hl.trans_lt hn)
      ((Nat.sub_le _ _).trans_lt hn) (forms_lt hb (le_refl _)) (forms_lt hc (ht.trans hn.le))
      (by rw [hm];exact hs)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hh : ∀ y ∈ (forms ys).map (fun f => f i), y < 2^h := by
    intro y h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact forms_lt hc (le_refl _) f hf i (Finset.mem_range.mp hi)
  have he := full_rank ht _ ((List.length_map _).trans hl) hh
  simp only [atCount,he]
  simp only [forms,List.map_map,Function.comp_def]

#print axioms evaluate_eq

end Gruppen2048.Binary.Third.Small.Packed
