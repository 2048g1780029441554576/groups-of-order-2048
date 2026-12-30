module

public import Gruppen2048.ChainFastRow

/-! # Sehr große Bahnenwälder in Stücken

Jedes Stück ist ein Baum an einem schon erreichten Zustand; seine Maske steht als fertige Zahl da. -/

@[expose] public section

namespace Gruppen2048.Chain.Many

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold Gruppen2048.Chain.Cell

variable {d k m : ℕ}

/-- Stück: Ansatzpunkt, Maske, Zahl der neuen Zustände. -/
abbrev Piece := ℕ × ℕ × ℕ

def pieceOk (ms : List (List ℕ)) (p : Piece) (t : Forest.Tr) : Bool :=
  Forest.below ms.length t && (fastMask ms t p.1 == p.2.1 && Forest.size t == p.2.2)

def Reach (ms : List (List ℕ)) (p : Piece) : Prop := ∃ t, pieceOk ms p t = true

def joined : List Piece → ℕ → Bool
  | [], _ => true
  | p::ps, a => a.testBit p.1 && joined ps (a ||| p.2.1)

def cover : List Piece → ℕ → ℕ
  | [], a => a
  | p::ps, a => cover ps (a ||| p.2.1)

def count (ps : List Piece) : ℕ := (ps.map fun p => p.2.2).sum

def coverOk (n : ℕ) (rs : List (ℕ × List Piece)) : Bool :=
  (rs.all fun r => decide (r.1 < 2^n) && joined r.2 (2^r.1)) && ((rs.map fun r => count r.2 + 1).sum == 2^n &&
    (rs.map fun r => cover r.2 (2^r.1)).foldr (· ||| ·) 0 == 2^(2^n) - 1)

theorem piece_walk {ms : List (List ℕ)} {S : ℕ → Prop} {f : ℕ → ℤ} (v : ℤ)
    (h : ∀ i < ms.length, ∀ x, S x → S (applyBits ms[i]! x) ∧ f (applyBits ms[i]! x) = f x) :
    ∀ (ps : List Piece) (L : List ℕ), (∀ y ∈ L, S y ∧ f y = v) → (∀ p ∈ ps, Reach ms p) → joined ps (Forest.listMask L) = true →
      ∃ L' : List ℕ, (∀ y ∈ L', S y ∧ f y = v) ∧ Forest.listMask L' = cover ps (Forest.listMask L) ∧ L'.length = L.length + count ps
  | [], L, hL, _, _ => ⟨L,hL,rfl,rfl⟩
  | p::ps, L, hL, hp, hj => by
    rw [joined,Bool.and_eq_true] at hj
    obtain ⟨t,ht⟩ := hp p List.mem_cons_self
    rw [pieceOk,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,fastMask_eq,Forest.visit_mask] at ht
    obtain ⟨t1,t2,t3⟩ := ht
    have hx := hL _ ((Forest.listMask_mem L p.1).mp hj.1)
    have hv := Forest.visit_good (fun i x => applyBits ms[i]! x) (S := S) (f := f) h t p.1 t1 hx.1
    have e : Forest.listMask (L ++ Forest.visit (fun i x => applyBits ms[i]! x) t p.1) = Forest.listMask L ||| p.2.1 := by
      rw [Forest.listMask_append,t2]
    obtain ⟨L',h1,h2,h3⟩ := piece_walk v h ps (L ++ Forest.visit (fun i x => applyBits ms[i]! x) t p.1) (by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hL y hy
      · exact ⟨(hv y hy).1,(hv y hy).2.trans hx.2⟩) (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (by rw [e]; exact hj.2)
    refine ⟨L',h1,by rw [h2,e]; rfl,?_⟩
    rw [h3,List.length_append,Forest.visit_length,t3,count,count,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem pieces_sum {ms : List (List ℕ)} {n : ℕ} {f : ℕ → ℤ} {rs : List (ℕ × List Piece)}
    (h : ∀ i < ms.length, ∀ x < 2^n, applyBits ms[i]! x < 2^n ∧ f (applyBits ms[i]! x) = f x)
    (hr : ∀ r ∈ rs, ∀ p ∈ r.2, Reach ms p) (hc : coverOk n rs = true) :
    ((List.range (2^n)).map f).sum = (rs.map fun r => ((count r.2 + 1 : ℕ) : ℤ) * f r.1).sum := by
  rw [coverOk,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hc
  obtain ⟨c1,c2,c3⟩ := hc
  have key : ∀ qs : List (ℕ × List Piece), (∀ r ∈ qs, (r.1 < 2^n ∧ joined r.2 (2^r.1) = true) ∧ ∀ p ∈ r.2, Reach ms p) →
      ∃ L : List ℕ, Forest.listMask L = (qs.map fun r => cover r.2 (2^r.1)).foldr (· ||| ·) 0 ∧
        L.length = (qs.map fun r => count r.2 + 1).sum ∧ (L.map f).sum = (qs.map fun r => ((count r.2 + 1 : ℕ) : ℤ) * f r.1).sum := by
    intro qs
    induction qs with
    | nil => intro _; exact ⟨[],rfl,rfl,rfl⟩
    | cons r qs ih =>
      intro hq
      obtain ⟨L,l1,l2,l3⟩ := ih fun q hq' => hq q (List.mem_cons_of_mem _ hq')
      obtain ⟨⟨r1,r2⟩,r3⟩ := hq r List.mem_cons_self
      have e : Forest.listMask [r.1] = 2^r.1 := Nat.or_zero _
      obtain ⟨K,k1,k2,k3⟩ := piece_walk (S := (· < 2^n)) (f := f) (f r.1) h r.2 [r.1]
        (fun y hy => by rw [List.mem_singleton.mp hy]; exact ⟨r1,rfl⟩) r3 (by rw [e]; exact r2)
      rw [e] at k2
      have k4 : K.length = count r.2 + 1 := by rw [k3,List.length_singleton,Nat.add_comm]
      refine ⟨K++L,?_,?_,?_⟩
      · rw [Forest.listMask_append,k2,l1]; rfl
      · rw [List.length_append,k4,l2]; rfl
      · rw [List.map_append,List.sum_append,l3,List.map_congr_left (g := fun _ => f r.1) (fun y hy => (k1 y hy).2),List.map_const',
          List.sum_replicate,k4,nsmul_eq_mul]; rfl
  obtain ⟨L,l1,l2,l3⟩ := key rs fun r hr' => by
    have := List.all_eq_true.mp c1 r hr'
    rw [Bool.and_eq_true] at this
    exact ⟨⟨of_decide_eq_true this.1,this.2⟩,hr r hr'⟩
  have hs : List.range (2^n) ⊆ L := by
    intro z hz
    rw [← Forest.listMask_mem,l1,c3,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (List.mem_range.mp hz)
  have hp := (List.nodup_range.subperm hs).perm_of_length_le (by rw [l2,c2,List.length_range])
  rw [(hp.map f).sum_eq,l3]

def dotCount : List (ℕ × List Piece) → List ℤ → ℤ
  | r::rs, v::vs => ((count r.2 + 1 : ℕ) : ℤ) * v + dotCount rs vs
  | _, _ => 0

theorem dotCount_ok (f : ℕ → ℤ) : ∀ (ts : List (ℕ × List Piece)) (vs : List ℤ), (ts.map Prod.fst).map f = vs →
    (ts.map fun r => ((count r.2 + 1 : ℕ) : ℤ) * f r.1).sum = dotCount ts vs
  | [], _, h => by rw [← h]; rfl
  | r::ts, vs, h => by
    rw [← h]
    change _ + (ts.map fun r => ((count r.2 + 1 : ℕ) : ℤ) * f r.1).sum = _ + dotCount ts ((ts.map Prod.fst).map f)
    rw [dotCount_ok f ts _ rfl]

/-- Zeile, in der jedes Label fest ist, aus einem Wald in Stücken. -/
theorem piece_value {ps : Places} {px gs as bs cs : List ℕ} {rr : List (List ℕ)} {ls : List (List ℕ × ℤ)} (hp : GoodPlaces d m ps)
    (hf : frameCheck d k px gs as = true) (hs : Sieve (decode k as) ls) (hb : spanOk d k gs as bs cs rr = true) (hn : bs.length = d*k)
    {x : ℕ} {rs : List Motion} {ms : List (List ℕ)} {ts : List (ℕ × List Piece)} (hc : fastRow d k px gs as bs x rs ms = true)
    (hr : ∀ r ∈ ts, ∀ p ∈ r.2, Reach ms p) (ht : coverOk (d*k) ts = true)
    {vs : List ℤ} (hv : (ts.map Prod.fst).map (labelValue d m k ps gs as ls x) = vs)
    {v : ℤ} (hd : dotCount ts vs = v) : keySum d m k ps gs as ls x = v := by
  have hfull : labelList d k gs as = List.range (2^(d*k)) := by
    have h1 := (span_perm hb).length_eq
    rw [labelSpan,List.length_map,List.length_range,hn] at h1
    have h2 : (labelList d k gs as).Sublist (List.range ((2^d)^k)) := List.filter_sublist
    rw [← pow_mul] at h2
    exact h2.eq_of_length (by rw [← h1,List.length_range])
  simp only [frameCheck,Bool.and_eq_true] at hf
  simp only [fastRow,movesOk,Bool.and_eq_true] at hc
  obtain ⟨c1,c2,c3,c4,c5⟩ := hc
  have c4 := beq_iff_eq.mp c4
  have e1 := decode_encodes (of_decide_eq_true hf.1)
  have hg := dualCheck_ok e1 hf.2.1
  have ha := decode_encodes (of_decide_eq_true hf.2.2)
  obtain ⟨h1,h2,h3⟩ := (linePairs_mem d gs _ _).mp (List.contains_iff_mem.mp c1)
  obtain ⟨a,ha'⟩ := (validPair_range hg.apply (⟨x / 2^d,h1⟩,⟨x % 2^d,h2⟩)).mp h3
  have q1 : x / 2^d = covecCode a.l := by rw [← pairKey_fst_val,ha']
  have q2 : x % 2^d = covecCode a.b := by rw [← pairKey_snd_val,ha']
  rw [q1,q2] at c3
  have hm := label_moves hp e1 hg ha hs a rs c2 c3
  rw [← q1,← q2] at hm
  rw [← hd,← dotCount_ok (labelValue d m k ps gs as ls x) ts vs hv,← pieces_sum (n := d*k) (ms := ms) (f := labelValue d m k ps gs as ls x) (by
    intro i hi z hz2
    have hz : z ∈ labelList d k gs as := by rw [hfull]; exact List.mem_range.mpr hz2
    rw [c4] at hi
    have r1 := List.all_eq_true.mp c5 i (List.mem_range.mpr hi)
    rw [Bool.and_eq_true] at r1
    have r2 : applyBits ms[i]! z = moveLabel d k (rs[i]!).2.1 (rs[i]!).2.2 z :=
      lin_ext (lin_apply _) (lin_move fun y hy => of_decide_eq_true (List.all_eq_true.mp r1.1 y hy)) (d*k)
        (fun b hb => beq_iff_eq.mp (List.all_eq_true.mp r1.2 b (List.mem_range.mpr hb))) z hz2
    rw [r2]
    have r3 := hm i hi z hz
    rw [hfull,List.mem_range] at r3
    exact r3) hr ht,← hfull,keySum,labelCodes_eq,List.map_map]
  rfl

end Gruppen2048.Chain.Many
