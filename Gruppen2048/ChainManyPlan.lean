module

public import Gruppen2048.ChainManyRow
public import Gruppen2048.ChainManyMove
public import Gruppen2048.ChainForest

/-! # Bahnen auf den Labels und den Schlüsseln -/

@[expose] public section

namespace Gruppen2048.Chain.Many

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold Gruppen2048.Chain.Cell

variable {d k m : ℕ}

theorem encodes_unpack {n : ℕ} {R : First n} {xs : List ℕ} (h : Encodes R xs) (x : ℕ) : R (unpack n x) = unpack n (applyBits xs x) := by
  rw [unpack_applyBits h.1]
  conv_lhs => rw [vec_sum (unpack n x),map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,h.2.2 j]

/-- Vertauschen zweier gepackter Matrizen. -/
def commutes (n : ℕ) (xs ys : List ℕ) : Bool := (List.range n).all fun i => applyBits xs ys[i]! == applyBits ys xs[i]!

theorem commutes_ok {n : ℕ} {R S : First n} {xs ys : List ℕ} (hx : Encodes R xs) (hy : Encodes S ys) (h : commutes n xs ys = true) :
    R * S = S * R := by
  refine LinearEquiv.toLinearMap_injective (LinearMap.ext fun w => ?_)
  rw [vec_sum w,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul]
  congr 1
  change R (S (unit i)) = S (R (unit i))
  rw [hx.2.2,hy.2.2,encodes_unpack hx,encodes_unpack hy,beq_iff_eq.mp (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))]

/-! ## Label -/

def recode (d : ℕ) (l : List ℕ) : ℕ := l.foldr (fun x a => x + 2^d * a) 0

theorem recode_digits (d : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, x < 2^d) → digits d l.length (recode d l) = l ∧ recode d l < (2^d)^l.length
  | [], _ => ⟨rfl,Nat.one_pos⟩
  | x :: l, h => by
    have hx := h x List.mem_cons_self
    obtain ⟨h1,h2⟩ := recode_digits d l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hp := Nat.two_pow_pos d
    have h3 : (x + 2^d * recode d l) / 2^d = recode d l := by
      rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hx,zero_add]
    constructor
    · change (List.range (l.length+1)).map (fun j => (x + 2^d * recode d l) / (2^d)^j % 2^d) = _
      rw [List.range_succ_eq_map,List.map_cons,List.map_map,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
      congr 1
      conv_rhs => rw [← h1]
      refine List.map_congr_left fun j _ => ?_
      change (x + 2^d * recode d l) / (2^d)^(j+1) % 2^d = _
      rw [pow_succ',← Nat.div_div_eq_div_mul,h3]
    · change x + 2^d * recode d l < (2^d)^(l.length+1)
      rw [pow_succ']
      calc x + 2^d * recode d l < 2^d + 2^d * recode d l := Nat.add_lt_add_right hx _
        _ = 2^d * (recode d l + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2

/-- Die Wirkung von (R,S) auf gepackte Label; rg sind duale Spalten von R, sc Spalten von S⁻¹. -/
def moveLabel (d k : ℕ) (rg sc : List ℕ) (z : ℕ) : ℕ :=
  let us := digits d k z
  recode d ((List.range k).map fun j => applyBits rg (applyBits us sc[j]!))

def labelList (d k : ℕ) (gs as : List ℕ) : List ℕ := (List.range ((2^d)^k)).filter fun z => labelOk k gs as (digits d k z)

theorem labelCodes_eq (gs as : List ℕ) : labelCodes d k gs as = (labelList d k gs as).map (digits d k) := by
  rw [labelCodes,labelList,List.filter_map]; rfl

theorem labelList_nodup (gs as : List ℕ) : (labelList d k gs as).Nodup := List.nodup_range.filter _

theorem moveLabel_ok {R : First d} {T : First k} {rg sc : List ℕ} (hr : DualColumns R rg) (ht : Encodes T sc)
    {z : ℕ} {u : Fin k → Covec d} (hu : Coded (digits d k z) u) :
    Coded (digits d k (moveLabel d k rg sc z)) (shift R T⁻¹ u) ∧ moveLabel d k rg sc z < (2^d)^k := by
  let l := (List.range k).map fun j => applyBits rg (applyBits (digits d k z) sc[j]!)
  have hl : l.length = k := by rw [List.length_map,List.length_range]
  have hv : ∀ j : Fin k, applyBits rg (applyBits (digits d k z) sc[j.val]!) = covecCode (shift R T⁻¹ u j) := by
    intro j
    rw [(codes_apply hu _).2,hr.apply,← ht.2.2 j]; rfl
  have hb : ∀ x ∈ l, x < 2^d := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    rw [hv ⟨j,List.mem_range.mp hj⟩]; exact covec_bound _
  obtain ⟨h1,h2⟩ := recode_digits d l hb
  rw [hl] at h1 h2
  refine ⟨⟨by rw [digits,List.length_map,List.length_range],fun j => ?_⟩,h2⟩
  change (digits d k (recode d l))[j.val]! = _
  rw [h1,getElem!_pos l j.val (hl.symm ▸ j.isLt)]
  simp only [l,List.getElem_map,List.getElem_range]
  exact hv j

theorem mem_labels {P : First d} {A : First k} {gs as : List ℕ} (hg : DualColumns P gs) (ha : Encodes A as) (z : ℕ) :
    z ∈ labelList d k gs as ↔ z < (2^d)^k ∧ ∃ u : Labels P A, Coded (digits d k z) u.1 := by
  rw [labelList,List.mem_filter,List.mem_range]
  refine and_congr_right fun hz => ?_
  have hc := label_coded (d := d) (k := k) ⟨z,hz⟩
  constructor
  · intro h; exact ⟨⟨_,(label_ok hg ha hc).mp h⟩,hc⟩
  · rintro ⟨u,hu⟩; exact (label_ok hg ha hu).mpr u.2

/-- Eine Bewegung: Spalten von R, duale Spalten von R, Spalten von S⁻¹. -/
abbrev Motion := List ℕ × List ℕ × List ℕ

def motionOk (d k : ℕ) (px as : List ℕ) (r : Motion) : Bool :=
  decide (GoodMatrix d r.1) && (dualCheck d r.1 r.2.1 && (decide (GoodMatrix k r.2.2) && (commutes d r.1 px && commutes k r.2.2 as)))

/-- Die Bewegung hält den Schlüssel fest. -/
def holds (C b : ℕ) (r : Motion) : Bool := applyBits r.2.1 C == C && (applyBits r.2.1 b == b || applyBits r.2.1 b == b ^^^ C)

theorem code_inj {a b : Covec d} (h : covecCode a = covecCode b) : a = b :=
  (covecEquiv d).injective (Fin.ext (by rw [covecEquiv_val,covecEquiv_val]; exact h))

noncomputable def keyRoot {P : First d} (a : LineKey P) : Root P := ⟨toFrame P (a,⟨0,rfl⟩,0),rfl⟩

theorem worth_key {P : First d} {A : First k} {R : First d} {S : First k} (hR : R * P = P * R) (hS : S * A = A * S)
    {ls : List (List ℕ × ℤ)} (hs : Sieve A ls) (a : LineKey P) (u : Labels P A) :
    worth P A ls (pullForm R a.l) (pullForm R a.b) (shift R S u.1) = worth P A ls a.l a.b u.1 := by
  have h := worth_move hR hS hs (keyRoot a) u
  have h1 : (keyRoot a).1.C = a.l := rfl
  have h2 : (keyRoot a).1.b = a.b := by
    change a.b + (0:F) • a.l = a.b
    rw [zero_smul,add_zero]
  rwa [h1,h2] at h

/-- Die Summe über alle Label als Summe über Bahnen. -/
theorem label_orbits {P : First d} {A : First k} {ps : Places} {px gs as : List ℕ} {ls : List (List ℕ × ℤ)}
    (hp : GoodPlaces d m ps) (hx : Encodes P px) (hg : DualColumns P gs) (ha : Encodes A as) (hs : Sieve A ls)
    (a : LineKey P) (rs : List Motion) (hr : rs.all (motionOk d k px as) = true)
    (hh : rs.all (holds (covecCode a.l) (covecCode a.b)) = true) (ts : List (ℕ × Forest.Tr))
    (hc : Forest.check (fun i z => moveLabel d k (rs[i]!).2.1 (rs[i]!).2.2 z) rs.length ts (labelList d k gs as) = true) :
    ((labelCodes d k gs as).map fun us => worthCell d m k ps (tests d) gs (coeffWords ps gs) as ls (covecCode a.l) (covecCode a.b) us).sum =
      (ts.map fun r => ((Forest.size r.2 + 1 : ℕ) : ℤ) *
        worthCell d m k ps (tests d) gs (coeffWords ps gs) as ls (covecCode a.l) (covecCode a.b) (digits d k r.1)).sum := by
  rw [labelCodes_eq,List.map_map]
  refine Forest.forest_sum _ (labelList_nodup gs as) hc (f := fun z =>
    worthCell d m k ps (tests d) gs (coeffWords ps gs) as ls (covecCode a.l) (covecCode a.b) (digits d k z)) ?_
  intro i hi z hz
  have hmem : rs[i]! ∈ rs := by rw [getElem!_pos rs i hi]; exact List.getElem_mem hi
  have h1 := List.all_eq_true.mp hr _ hmem
  have h2 := List.all_eq_true.mp hh _ hmem
  generalize rs[i]! = r at h1 h2 ⊢
  obtain ⟨rx,rg,sc⟩ := r
  simp only [motionOk,Bool.and_eq_true] at h1
  obtain ⟨c1,c2,c3,c4,c5⟩ := h1
  have e1 := decode_encodes (of_decide_eq_true c1)
  have e3 := decode_encodes (of_decide_eq_true c3)
  have e2 := dualCheck_ok e1 c2
  have hR := commutes_ok e1 hx c4
  have hT := commutes_ok e3 ha c5
  have hS : (decode k sc)⁻¹ * A = A * (decode k sc)⁻¹ := (Commute.inv_left (show Commute (decode k sc) A from hT))
  obtain ⟨hz1,u,hu⟩ := (mem_labels hg ha z).mp hz
  obtain ⟨m1,m2⟩ := moveLabel_ok e2 e3 hu
  have hf := shift_fixed hR hS u.2
  refine ⟨(mem_labels hg ha _).mpr ⟨m2,⟨_,hf⟩,m1⟩,?_⟩
  have hQ := lineForm_ne_zero a.l a.b a.nz a.ne
  rw [← worth_value hp (tests_cover d) hg ha m1 hQ ls,← worth_value hp (tests_cover d) hg ha hu hQ ls,
    ← worth_key hR hS hs a u]
  simp only [holds,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h2
  have k1 : pullForm (decode d rx) a.l = a.l := code_inj (by rw [← e2.apply]; exact h2.1)
  rw [k1]
  refine worth_line P A ls _ ?_
  rcases h2.2 with h | h
  · rw [show pullForm (decode d rx) a.b = a.b from code_inj (by rw [← e2.apply]; exact h)]
  · have k2 : pullForm (decode d rx) a.b = a.b + (1:F) • a.l := code_inj (by rw [← e2.apply,one_smul,covec_add]; exact h)
    rw [k2,line_shift]

/-! ## Schlüssel -/

def keyMove (d : ℕ) (rg : List ℕ) (x : ℕ) : ℕ :=
  let C := applyBits rg (x / 2^d)
  let b := applyBits rg (x % 2^d)
  C * 2^d + min b (b ^^^ C)

def keyList (d : ℕ) (gs : List ℕ) : List ℕ := (linePairs d gs).map fun p => p.1 * 2^d + p.2

def driftOk (d : ℕ) (px : List ℕ) (r : List ℕ × List ℕ) : Bool :=
  decide (GoodMatrix d r.1) && (dualCheck d r.1 r.2 && commutes d r.1 px)

theorem pairs_nodup (gs : List ℕ) : (linePairs d gs).Nodup := by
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

theorem split_key {x y : ℕ} (h : y < 2^d) : (x * 2^d + y) / 2^d = x ∧ (x * 2^d + y) % 2^d = y := by
  rw [mul_comm]
  exact ⟨by rw [Nat.mul_add_div (Nat.two_pow_pos d),Nat.div_eq_of_lt h,add_zero],by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt h]⟩

theorem mem_keys {P : First d} {gs : List ℕ} (hg : DualColumns P gs) (x : ℕ) :
    x ∈ keyList d gs ↔ ∃ a : LineKey P, x = covecCode a.l * 2^d + covecCode a.b := by
  constructor
  · intro h
    obtain ⟨⟨l,b⟩,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨h1,h2,h3⟩ := (linePairs_mem d gs l b).mp hp
    obtain ⟨a,ha⟩ := (validPair_range hg.apply (⟨l,h1⟩,⟨b,h2⟩)).mp h3
    refine ⟨a,?_⟩
    rw [← pairKey_fst_val,← pairKey_snd_val,ha]
  · rintro ⟨a,rfl⟩
    refine List.mem_map.mpr ⟨(covecCode a.l,covecCode a.b),(linePairs_mem d gs _ _).mpr ⟨covec_bound _,covec_bound _,?_⟩,rfl⟩
    have := (validPair_range hg.apply (pairKey P a)).mpr ⟨a,rfl⟩
    rwa [pairKey_fst_val,pairKey_snd_val] at this

/-- Der verschobene Schlüssel. -/
theorem key_moved {P R : First d} (hR : R * P = P * R) {rg : List ℕ} (hr : DualColumns R rg) (a : LineKey P) :
    ∃ a' : LineKey P, keyMove d rg (covecCode a.l * 2^d + covecCode a.b) = covecCode a'.l * 2^d + covecCode a'.b ∧
      a'.l = pullForm R a.l ∧ ∃ e : F, a'.b = pullForm R a.b + e • pullForm R a.l := by
  obtain ⟨h1,h2⟩ := split_key (d := d) (x := covecCode a.l) (covec_bound a.b)
  let f := moveRoot hR (keyRoot a)
  have fC : f.1.C = pullForm R a.l := rfl
  have fb : f.1.b = pullForm R a.b := by
    change pullForm R (a.b + (0:F) • a.l) = _
    rw [zero_smul,add_zero]
  obtain ⟨⟨a',e⟩,he⟩ := (root_bijective P).2 f
  have g1 : a'.l = pullForm R a.l := (congrArg (fun z : Root P => z.1.C) he).trans fC
  have g2 : a'.b + e • a'.l = pullForm R a.b := (congrArg (fun z : Root P => z.1.b) he).trans fb
  have g3 : a'.b = pullForm R a.b + e • pullForm R a.l := by
    rw [← g2,g1,add_assoc,← add_smul,CharTwo.add_self_eq_zero,zero_smul,add_zero]
  refine ⟨a',?_,g1,e,g3⟩
  unfold keyMove
  dsimp only
  rw [h1,h2,hr.apply,hr.apply,g1]
  congr 1
  have g4 := a'.small
  rw [covec_add,g1] at g4
  rcases dich e with r | r
  · rw [r,zero_smul,add_zero] at g3
    rw [g3] at g4 ⊢
    exact Nat.min_eq_left g4
  · rw [r,one_smul] at g3
    have g5 : pullForm R a.b = a'.b + pullForm R a.l := by rw [g3,add_assoc,twice_covec,add_zero]
    rw [g5,covec_add,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    exact Nat.min_eq_right g4

/-- Der Beitrag eines Schlüssels. -/
def keySum (d m k : ℕ) (ps : Places) (gs as : List ℕ) (ls : List (List ℕ × ℤ)) (x : ℕ) : ℤ :=
  ((labelCodes d k gs as).map fun us => worthCell d m k ps (tests d) gs (coeffWords ps gs) as ls (x / 2^d) (x % 2^d) us).sum

theorem keySum_eq {P : First d} {A : First k} {ps : Places} {gs as : List ℕ} {ls : List (List ℕ × ℤ)}
    (hp : GoodPlaces d m ps) (hg : DualColumns P gs) (ha : Encodes A as) [Fintype (Labels P A)] (a : LineKey P) :
    keySum d m k ps gs as ls (covecCode a.l * 2^d + covecCode a.b) = ∑ u : Labels P A, worth P A ls a.l a.b u.1 := by
  obtain ⟨h1,h2⟩ := split_key (d := d) (x := covecCode a.l) (covec_bound a.b)
  rw [keySum,h1,h2]
  exact (label_sum hg ha _ _ fun u us hu =>
    worth_value hp (tests_cover d) hg ha hu (lineForm_ne_zero a.l a.b a.nz a.ne) ls).symm

theorem key_orbits {P : First d} {A : First k} {ps : Places} {px gs as : List ℕ} {ls : List (List ℕ × ℤ)}
    (hp : GoodPlaces d m ps) (hx : Encodes P px) (hg : DualColumns P gs) (ha : Encodes A as) (hs : Sieve A ls)
    (rs : List (List ℕ × List ℕ)) (hr : rs.all (driftOk d px) = true) (ts : List (ℕ × Forest.Tr))
    (hc : Forest.check (fun i x => keyMove d (rs[i]!).2 x) rs.length ts (keyList d gs) = true) :
    tailSum d m k ps gs as ls 0 = (ts.map fun r => ((Forest.size r.2 + 1 : ℕ) : ℤ) * keySum d m k ps gs as ls r.1).sum := by
  classical
  let _ : Fintype (Labels P A) := Fintype.ofFinite _
  have hsplit : ∀ p ∈ linePairs d gs, (p.1 * 2^d + p.2) / 2^d = p.1 ∧ (p.1 * 2^d + p.2) % 2^d = p.2 := fun p hp' =>
    split_key ((linePairs_mem d gs p.1 p.2).mp hp').2.1
  have hn : (keyList d gs).Nodup := by
    refine List.Nodup.map_on (fun p hp' q hq h => ?_) (pairs_nodup gs)
    have h1 := hsplit p hp'
    have h2 := hsplit q hq
    rw [h] at h1
    exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  have h0 : tailSum d m k ps gs as ls 0 = ((keyList d gs).map (keySum d m k ps gs as ls)).sum := by
    unfold tailSum
    rw [List.drop_zero,keyList,List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p hp' => ?_)
    obtain ⟨h1,h2⟩ := hsplit p hp'
    change _ = keySum d m k ps gs as ls (p.1 * 2^d + p.2)
    rw [keySum,h1,h2]
  rw [h0]
  refine Forest.forest_sum _ hn hc ?_
  intro i hi x hxm
  have hmem : rs[i]! ∈ rs := by rw [getElem!_pos rs i hi]; exact List.getElem_mem hi
  have h1 := List.all_eq_true.mp hr _ hmem
  generalize rs[i]! = r at h1 ⊢
  obtain ⟨rx,rg⟩ := r
  simp only [driftOk,Bool.and_eq_true] at h1
  obtain ⟨c1,c2,c4⟩ := h1
  have e1 := decode_encodes (of_decide_eq_true c1)
  have e2 := dualCheck_ok e1 c2
  have hR := commutes_ok e1 hx c4
  obtain ⟨a,rfl⟩ := (mem_keys hg x).mp hxm
  obtain ⟨a',q1,q2,e,q3⟩ := key_moved hR e2 a
  change keyMove d rg _ ∈ _ ∧ keySum d m k ps gs as ls (keyMove d rg _) = _
  rw [q1]
  refine ⟨(mem_keys hg _).mpr ⟨a',rfl⟩,?_⟩
  rw [keySum_eq hp hg ha a',keySum_eq hp hg ha a]
  have hS : (1 : First k) * A = A * 1 := by rw [one_mul,mul_one]
  let g : Labels P A → Labels P A := fun u => ⟨shift (decode d rx) 1 u.1,shift_fixed hR hS u.2⟩
  have hgi : Function.Injective g := by
    intro u v h
    refine Subtype.ext (funext fun j => LinearMap.ext fun w => ?_)
    have h1 := LinearMap.congr_fun (congrFun (congrArg Subtype.val h) j) (decode d rx w)
    change muX u.1 (unit j) ((decode d rx).symm (decode d rx w)) = muX v.1 (unit j) ((decode d rx).symm (decode d rx w)) at h1
    rwa [LinearEquiv.symm_apply_apply,muX_unit,muX_unit] at h1
  refine (Fintype.sum_bijective g (Finite.injective_iff_bijective.mp hgi) _ _ fun u => ?_).symm
  rw [q2,q3,← worth_key hR hS hs a u]
  exact (worth_line P A ls _ (line_shift _ _ _)).symm

/-- Ein Schlüsselwert aus den Bahnen seiner Label. -/
theorem key_value {P : First d} {A : First k} {ps : Places} {px gs as : List ℕ} {ls : List (List ℕ × ℤ)}
    (hp : GoodPlaces d m ps) (hx : Encodes P px) (hg : DualColumns P gs) (ha : Encodes A as) (hs : Sieve A ls)
    (C b : ℕ) (hv : (C,b) ∈ linePairs d gs) (rs : List Motion) (hr : rs.all (motionOk d k px as) = true)
    (hh : rs.all (holds C b) = true) (ts : List (ℕ × Forest.Tr))
    (hc : Forest.check (fun i z => moveLabel d k (rs[i]!).2.1 (rs[i]!).2.2 z) rs.length ts (labelList d k gs as) = true) :
    keySum d m k ps gs as ls (C * 2^d + b) = (ts.map fun r => ((Forest.size r.2 + 1 : ℕ) : ℤ) *
        worthCell d m k ps (tests d) gs (coeffWords ps gs) as ls C b (digits d k r.1)).sum := by
  obtain ⟨h1,h2,h3⟩ := (linePairs_mem d gs C b).mp hv
  obtain ⟨a,ha'⟩ := (validPair_range hg.apply (⟨C,h1⟩,⟨b,h2⟩)).mp h3
  have e1 : C = covecCode a.l := by rw [← pairKey_fst_val,ha']
  have e2 : b = covecCode a.b := by rw [← pairKey_snd_val,ha']
  rw [e1,e2] at hh ⊢
  obtain ⟨s1,s2⟩ := split_key (d := d) (x := covecCode a.l) (covec_bound a.b)
  rw [keySum,s1,s2]
  exact label_orbits hp hx hg ha hs a rs hr hh ts hc

end Gruppen2048.Chain.Many
