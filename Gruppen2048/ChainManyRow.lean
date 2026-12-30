module

public import Gruppen2048.ChainManyTotal

/-! # Ausführbare Zeilensummen für beliebiges k -/

@[expose] public section

namespace Gruppen2048.Chain.Many

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold Gruppen2048.Chain.Cell

variable {d k m : ℕ}

/-- Die k Zeilen eines gepackten Labels. -/
def digits (d k z : ℕ) : List ℕ := (List.range k).map fun j => z / (2^d)^j % 2^d

/-- Die Forderung an ein festes Label. -/
def labelOk (k : ℕ) (gs as us : List ℕ) : Bool :=
  (List.range k).all fun j => applyBits gs us[j]! == applyBits us as[j]!

def labelCodes (d k : ℕ) (gs as : List ℕ) : List (List ℕ) :=
  ((List.range ((2^d)^k)).map (digits d k)).filter (labelOk k gs as)

theorem digits_get (d : ℕ) {k : ℕ} (z : ℕ) (j : Fin k) : (digits d k z)[j.val]! = z / (2^d)^j.val % 2^d := by
  have hj : j.val < (digits d k z).length := by rw [digits,List.length_map,List.length_range]; exact j.isLt
  rw [getElem!_pos (digits d k z) j.val hj]
  simp only [digits,List.getElem_map,List.getElem_range]

noncomputable def labelEquiv (d k : ℕ) : Fin ((2^d)^k) ≃ (Fin k → Covec d) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (covecEquiv d).symm)

theorem label_coded (z : Fin ((2^d)^k)) : Coded (digits d k z.val) (labelEquiv d k z) := by
  refine ⟨by rw [digits,List.length_map,List.length_range],fun j => ?_⟩
  rw [digits_get]
  change _ = covecCode ((covecEquiv d).symm (finFunctionFinEquiv.symm z j))
  rw [covecEquiv_symm_code]
  exact (finFunctionFinEquiv_symm_apply_val z j).symm

theorem codes_apply {us : List ℕ} {u : Fin k → Covec d} (hu : Coded us u) (x : ℕ) :
    applyBits us x < 2^d ∧ applyBits us x = covecCode (muX u (unpack k x)) := by
  have h1 : applyBits us x < 2^d := applyBits_lt (by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
    have := hu.2 ⟨j,hu.1 ▸ hj⟩
    rw [getElem!_pos us j hj] at this
    rw [this]; exact covec_bound _) x
  refine ⟨h1,unpack_bounded_inj h1 (covec_bound _) ?_⟩
  rw [covecCodec_code,unpack_applyBits hu.1]
  have h2 : muX u (unpack k x) = ∑ j, unpack k x j • u j := by
    refine LinearMap.ext fun v => ?_
    rw [muX_apply,LinearMap.sum_apply]; rfl
  rw [h2,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,hu.2 j,covecCodec_code]

theorem label_ok {P : First d} {A : First k} {gs as : List ℕ} (hg : DualColumns P gs) (ha : Encodes A as)
    {us : List ℕ} {u : Fin k → Covec d} (hu : Coded us u) : labelOk k gs as us = true ↔ MuFixed P A u := by
  have h : ∀ j : Fin k, (applyBits gs us[j.val]! == applyBits us as[j.val]!) = true ↔ pullForm P (u j) = muX u (A (unit j)) := by
    intro j
    rw [beq_iff_eq,hu.2 j,hg.apply,(codes_apply hu _).2,← ha.2.2 j]
    constructor
    · intro h
      exact (covecEquiv d).injective (Fin.ext (by rw [covecEquiv_val,covecEquiv_val]; exact h))
    · intro h; rw [h]
  rw [labelOk,List.all_eq_true]
  constructor
  · intro h1 j; exact (h j).mp (h1 j.val (List.mem_range.mpr j.isLt))
  · intro h1 j hj; exact (h ⟨j,List.mem_range.mp hj⟩).mpr (h1 ⟨j,_⟩)

theorem int_range (f : ℕ → ℤ) (n : ℕ) : ∑ i : Fin n, f i.val = ((List.range n).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ,List.range_succ,ih]

theorem filter_int {α : Type} (xs : List α) (f : α → Bool) (g : α → ℤ) :
    ((xs.filter f).map g).sum = (xs.map (fun x => if f x then g x else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons,← ih]
    by_cases h : f x = true
    · rw [ite_eq_left h,ite_eq_left h,List.map_cons,List.sum_cons]
    · rw [ite_eq_right h,ite_eq_right h,zero_add]

theorem label_sum {P : First d} {A : First k} {gs as : List ℕ} (hg : DualColumns P gs) (ha : Encodes A as)
    [Fintype (Labels P A)] (w : List ℕ → ℤ) (f : Labels P A → ℤ) (h : ∀ (u : Labels P A) us, Coded us u.1 → f u = w us) :
    ∑ u, f u = ((labelCodes d k gs as).map w).sum := by
  rw [labelCodes,filter_int,List.map_map,← int_range]
  refine Fintype.sum_of_injective (fun u : Labels P A => (labelEquiv d k).symm u.1)
    (fun a b h => Subtype.ext ((labelEquiv d k).symm.injective h)) _ _ ?_ ?_
  · intro z hz
    refine ite_eq_right fun e => hz ⟨⟨labelEquiv d k z,(label_ok hg ha (label_coded z)).mp e⟩,(labelEquiv d k).symm_apply_apply z⟩
  · intro u
    have hc := label_coded ((labelEquiv d k).symm u.1)
    rw [(labelEquiv d k).apply_symm_apply] at hc
    change f u = if labelOk k gs as (digits d k _) then w (digits d k _) else 0
    rw [ite_eq_left ((label_ok hg ha hc).mpr u.2)]
    exact h u _ hc

/-- Die Zeilensumme ab Schlüssel n. -/
def tailSum (d m k : ℕ) (ps : Places) (gs as : List ℕ) (ls : List (List ℕ × ℤ)) (n : ℕ) : ℤ :=
  (((linePairs d gs).drop n).map fun p => ((labelCodes d k gs as).map fun us =>
    worthCell d m k ps (tests d) gs (coeffWords ps gs) as ls p.1 p.2 us).sum).sum

theorem int_pairs (gs : List ℕ) (w : ℕ × ℕ → ℤ) : ((linePairs d gs).map w).sum =
    ∑ u : Fin (2^d) × Fin (2^d), if validPair gs u.1.val u.2.val then w (u.1.val,u.2.val) else 0 := by
  have h1 : (linePairs d gs).Nodup := by
    unfold linePairs
    refine List.nodup_flatMap.mpr ⟨fun a _ => ?_,?_⟩
    · unfold tails
      split
      · exact (List.nodup_range.filter _).map fun x y h => (Prod.mk.inj h).2
      · exact List.nodup_nil
    · refine List.nodup_range.imp fun {a b} hab x hx hy => ?_
      have hh : ∀ c, x ∈ tails (2^d) gs c → x.1 = c := by
        intro c hc
        unfold tails at hc
        split at hc
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc; rfl
        · exact absurd hc List.not_mem_nil
      exact hab ((hh a hx).symm.trans (hh b hy))
  rw [← List.sum_toFinset w h1,← Finset.sum_filter]
  refine (Finset.sum_bij (fun u _ => (u.1.val,u.2.val)) ?_ ?_ ?_ ?_).symm
  · intro u hu
    exact List.mem_toFinset.mpr ((linePairs_mem d gs _ _).mpr ⟨u.1.isLt,u.2.isLt,(Finset.mem_filter.mp hu).2⟩)
  · intro a _ b _ h
    exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)
  · rintro ⟨a,b⟩ h
    obtain ⟨h1,h2,h3⟩ := (linePairs_mem d gs a b).mp (List.mem_toFinset.mp h)
    exact ⟨(⟨a,h1⟩,⟨b,h2⟩),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩,rfl⟩
  · intro u _; rfl

/-- Der Beitrag des Paares (P,A) ist die ausführbare Zeilensumme. -/
theorem part_value {P : First d} {A : First k} {ps : Places} {gs as : List ℕ} {ls : List (List ℕ × ℤ)}
    (hp : GoodPlaces d m ps) (hg : DualColumns P gs) (ha : Encodes A as) (hs : Sieve A ls) :
    ((2^k * part P A : ℕ) : ℤ) = 2 * tailSum d m k ps gs as ls 0 := by
  classical
  let _ : Fintype (LineKey P) := Fintype.ofFinite _
  let _ : Fintype (Labels P A) := Fintype.ofFinite _
  rw [part_keys P A hs]
  congr 1
  unfold tailSum
  rw [List.drop_zero,int_pairs]
  refine Fintype.sum_of_injective (pairKey P) (pairKey_inj P) _ _ ?_ ?_
  · intro u hu
    exact ite_eq_right (fun h => hu ((validPair_range hg.apply u).mp h))
  · intro a
    rw [ite_eq_left ((validPair_range hg.apply _).mpr ⟨a,rfl⟩),pairKey_fst_val,pairKey_snd_val]
    exact label_sum hg ha _ _ fun u us hu =>
      worth_value hp (tests_cover d) hg ha hu (lineForm_ne_zero a.l a.b a.nz a.ne) ls

/-- Teilsumme über k Schlüssel und einen Abschnitt der Label. -/
def chunk (d m k : ℕ) (ps : Places) (gs as : List ℕ) (ls : List (List ℕ × ℤ)) (n c : ℕ) : ℤ :=
  let fs := coeffWords ps gs
  let zs := labelCodes d k gs as
  ((((linePairs d gs).drop n).take c).map fun p => (zs.map fun us => worthCell d m k ps (tests d) gs fs as ls p.1 p.2 us).sum).sum

theorem tail_step (ps : Places) (gs as : List ℕ) (ls : List (List ℕ × ℤ)) (n c : ℕ) {v w : ℤ}
    (hv : chunk d m k ps gs as ls n c = v) (hw : tailSum d m k ps gs as ls (n+c) = w) : tailSum d m k ps gs as ls n = v + w := by
  rw [← hv,← hw,tailSum,tailSum,chunk,← List.drop_drop,← List.sum_append,← List.map_append,List.take_append_drop]

theorem tail_end (ps : Places) (gs as : List ℕ) (ls : List (List ℕ × ℤ)) (n : ℕ) (h : (linePairs d gs).length ≤ n) :
    tailSum d m k ps gs as ls n = 0 := by
  rw [tailSum,List.drop_eq_nil_of_le h]; rfl

/-- Ein Feld der Tabelle, dessen Wert v = part P A ist. -/
theorem part_ok {xs gs as : List ℕ} {ps : Places} {ls : List (List ℕ × ℤ)} {v : ℕ} (hp : GoodPlaces d m ps)
    (hx : Encodes (decode d xs) xs) (hd : dualCheck d xs gs = true) (ha : Encodes (decode k as) as)
    (hs : Sieve (decode k as) ls) {t : ℤ} (ht : tailSum d m k ps gs as ls 0 = t) (hv : 2 * t = 2^k * v) :
    part (decode d xs) (decode k as) = v := by
  have h := part_value hp (dualCheck_ok hx hd) ha hs
  rw [ht,hv] at h
  push_cast at h
  have h2 : (2:ℤ)^k ≠ 0 := pow_ne_zero _ (by decide)
  exact_mod_cast mul_left_cancel₀ h2 h

/-- Die Gesamtzahl aus der Tabelle der Beiträge. -/
theorem fall_table {xs ys : List (List ℕ)} {ws vs : List ℕ} (hx : ClassList (representatives d xs ws))
    (hy : ClassList (representatives k ys vs)) (t : List ℕ → List ℕ → ℕ)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, part (decode d x) (decode k y) = t x y) {n : ℕ}
    (hn : ((xs.zip ws).map fun x => x.2 * ((ys.zip vs).map fun y => y.2 * t x.1 y.1).sum).sum = n * (frames d d * (frames k k * (2^k*2))))
    (h0 : 0 < frames d d * (frames k k * (2^k*2))) : Nat.card (FallTypes 0 d k) = n := by
  have h1 := fall_burnside d k hx
  rw [turn_size] at h1
  refine Nat.eq_of_mul_eq_mul_right h0 (h1.trans (Eq.trans ?_ hn))
  unfold representatives
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx' => ?_)
  change x.2 * contribution k (decode d x.1) = _
  rw [contribution_classes _ hy]
  unfold representatives
  rw [List.map_map]
  congr 2
  refine List.map_congr_left fun y hy' => ?_
  change y.2 * part (decode d x.1) (decode k y.1) = _
  rw [h _ (List.of_mem_zip hx').1 _ (List.of_mem_zip hy').1]

end Gruppen2048.Chain.Many
