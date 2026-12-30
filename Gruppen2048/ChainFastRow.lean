module

public import Gruppen2048.ChainLabelSpan

/-! # Schnelle Waldprüfung: Bewegungen als fertige Spaltenlisten -/

@[expose] public section

namespace Gruppen2048.Chain.Many

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold Gruppen2048.Chain.Cell

variable {d k m : ℕ}

/-- Jede Bewegung erhält Labelliste und Wert. -/
theorem label_moves {P : First d} {A : First k} {ps : Places} {px gs as : List ℕ} {ls : List (List ℕ × ℤ)}
    (hp : GoodPlaces d m ps) (hx : Encodes P px) (hg : DualColumns P gs) (ha : Encodes A as) (hs : Sieve A ls)
    (a : LineKey P) (rs : List Motion) (hr : rs.all (motionOk d k px as) = true)
    (hh : rs.all (holds (covecCode a.l) (covecCode a.b)) = true) :
    ∀ i < rs.length, ∀ z ∈ labelList d k gs as, moveLabel d k (rs[i]!).2.1 (rs[i]!).2.2 z ∈ labelList d k gs as ∧
      worthCell d m k ps (tests d) gs (coeffWords ps gs) as ls (covecCode a.l) (covecCode a.b) (digits d k (moveLabel d k (rs[i]!).2.1 (rs[i]!).2.2 z)) =
        worthCell d m k ps (tests d) gs (coeffWords ps gs) as ls (covecCode a.l) (covecCode a.b) (digits d k z) := by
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


/-- Rechnet x erst aus. -/
def keep (x : ℕ) (f : ℕ → ℕ) : ℕ := match x with
  | 0 => f 0
  | n+1 => f (n+1)

theorem keep_eq (x : ℕ) (f : ℕ → ℕ) : keep x f = f x := by cases x <;> rfl

def fastMask (ms : List (List ℕ)) : Forest.Tr → ℕ → ℕ
  | .nil, _ => 0
  | .node i c n, x => keep (applyBits ms[i]! x) fun y => 2^y ||| (fastMask ms c y ||| fastMask ms n x)

theorem fastMask_eq (ms : List (List ℕ)) : ∀ (t : Forest.Tr) (x : ℕ), fastMask ms t x = Forest.mask (fun i x => applyBits ms[i]! x) t x
  | .nil, _ => rfl
  | .node i c n, x => by rw [fastMask,keep_eq,fastMask_eq ms c,fastMask_eq ms n]; rfl

def fastCheck (ms : List (List ℕ)) (ts : List (ℕ × Forest.Tr)) (Z : List ℕ) : Bool :=
  (ts.all fun r => Forest.below ms.length r.2) && ((ts.map fun r => Forest.size r.2 + 1).sum == Z.length &&
    (ts.foldr (fun r a => (2^r.1 ||| fastMask ms r.2 r.1) ||| a) 0 == Forest.listMask Z))

theorem fastCheck_eq (ms : List (List ℕ)) (ts : List (ℕ × Forest.Tr)) (Z : List ℕ) :
    fastCheck ms ts Z = Forest.check (fun i x => applyBits ms[i]! x) ms.length ts Z := by
  rw [fastCheck,Forest.check]
  simp only [fastMask_eq]

theorem join_xor {d a b x y : ℕ} (ha : a < 2^d) (hb : b < 2^d) : (a ^^^ b) + 2^d * (x ^^^ y) = (a + 2^d * x) ^^^ (b + 2^d * y) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor,Nat.add_comm (a ^^^ b),Nat.add_comm a,Nat.add_comm b,Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow ha hb),
    Nat.testBit_two_pow_mul_add _ ha,Nat.testBit_two_pow_mul_add _ hb]
  split
  · exact Nat.testBit_xor ..
  · exact Nat.testBit_xor ..

theorem lin_recode (g : ℕ → ℕ → ℕ) (hg : ∀ j, Lin (g j)) (hb : ∀ j z, g j z < 2^d) : ∀ l : List ℕ, Lin fun z => recode d (l.map fun j => g j z)
  | [] => fun _ _ => (Nat.xor_self 0).symm
  | j::l => fun a b => by
    have h := lin_recode g hg hb l a b
    dsimp only at h
    change g j (a ^^^ b) + 2^d * recode d (l.map fun j => g j (a ^^^ b)) = _
    rw [h,hg j,join_xor (hb j a) (hb j b)]; rfl

theorem lin_move {rg sc : List ℕ} (h : ∀ x ∈ rg, x < 2^d) : Lin (moveLabel d k rg sc) :=
  lin_recode (fun j z => applyBits rg (applyBits (digits d k z) sc[j]!))
    (fun _ => (lin_apply rg).comp (lin_list (fun j z => z / (2^d)^j % 2^d) (lin_digit d) _ _)) (fun _ _ => applyBits_lt h _) (List.range k)

def movesOk (d k : ℕ) (rs : List Motion) (ms : List (List ℕ)) : Bool :=
  ms.length == rs.length && (List.range rs.length).all fun i => (rs[i]!).2.1.all (fun x => decide (x < 2^d)) &&
    (List.range (d*k)).all fun b => applyBits ms[i]! (2^b) == moveLabel d k (rs[i]!).2.1 (rs[i]!).2.2 (2^b)

def fastRow (d k : ℕ) (px gs as bs : List ℕ) (x : ℕ) (rs : List Motion) (ms : List (List ℕ)) : Bool :=
  (linePairs d gs).contains (x / 2^d,x % 2^d) && (rs.all (motionOk d k px as) && (rs.all (holds (x / 2^d) (x % 2^d)) && movesOk d k rs ms))

theorem fast_value {ps : Places} {px gs as bs cs : List ℕ} {rr : List (List ℕ)} {ls : List (List ℕ × ℤ)} (hp : GoodPlaces d m ps)
    (hf : frameCheck d k px gs as = true) (hs : Sieve (decode k as) ls) (hb : spanOk d k gs as bs cs rr = true) {x : ℕ} {rs : List Motion}
    {ms : List (List ℕ)} {ts : List (ℕ × Forest.Tr)} (hc : fastRow d k px gs as bs x rs ms = true) (ht : fastCheck ms ts (labelSpan bs) = true)
    {vs : List ℤ} (hv : (ts.map Prod.fst).map (labelValue d m k ps gs as ls x) = vs)
    {v : ℤ} (hd : dot ts vs = v) : keySum d m k ps gs as ls x = v := by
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
  rw [fastCheck_eq,check_perm (span_perm hb)] at ht
  have hsum := Forest.forest_sum _ (labelList_nodup gs as) ht (f := labelValue d m k ps gs as ls x) (by
    intro i hi z hz
    rw [c4] at hi
    have r1 := List.all_eq_true.mp c5 i (List.mem_range.mpr hi)
    rw [Bool.and_eq_true] at r1
    have hz2 : z < 2^(d*k) := by
      rw [pow_mul]; exact List.mem_range.mp (List.mem_filter.mp hz).1
    have r2 : applyBits ms[i]! z = moveLabel d k (rs[i]!).2.1 (rs[i]!).2.2 z :=
      lin_ext (lin_apply _) (lin_move fun y hy => of_decide_eq_true (List.all_eq_true.mp r1.1 y hy)) (d*k)
        (fun b hb => beq_iff_eq.mp (List.all_eq_true.mp r1.2 b (List.mem_range.mpr hb))) z hz2
    rw [r2]
    exact hm i hi z hz)
  rw [← hd,← dot_ok (labelValue d m k ps gs as ls x) ts vs hv,← hsum,keySum,labelCodes_eq,List.map_map]
  rfl

end Gruppen2048.Chain.Many
