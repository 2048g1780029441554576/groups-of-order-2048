module

public import Gruppen2048.ChainKernAuto

/-! # Vollständigkeit der geprüften Automorphismenliste -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC Gruppen2048.PC.Mark
open Gruppen2048.Flat.Mask (slot Word)
open Gruppen2048.Flat.S (X D Bits valQ form field mon Pos)

open scoped commutatorElement

def rowR (y : Typ) (c : ℕ) : Row := rowX 3 (tabS y c) (tabP y c) 0 4
def rowsU (y : Typ) (c : ℕ) : PC.Code := rowsX 3 (tabS y c) (tabP y c) 1 4

theorem lift_list {G : Type} [Group G] (K : Subgroup G) (l : List G) (h : ∀ g ∈ l, g ∈ K) : ∃ us : List K, us.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons g l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨us,hu⟩ := ih h.2
    exact ⟨⟨g,h.1⟩::us,by rw [List.map_cons,hu]⟩

theorem Frame.site {Q : Type} [Group Q] {a : Base Q} {s : Std Q a.c} {y : Typ} {c : ℕ} (f : Frame s 5 3 (tabS y c) (tabP y c))
    (hc : Nat.card Q = 2^9) : ∃ S : Site a (rowR y c) (rowsU y c), S.x :: S.us.map Subtype.val = f.list 0 5 := by
  have hp : Presents (rowR y c :: rowsU y c) (f.x 0 :: f.list 1 4) := by
    have := f.presents hc
    rw [f.list_succ] at this; exact this
  obtain ⟨us,hu⟩ := lift_list a.ker (f.list 1 4) fun g hg => by
    change a.c g = 0
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      rw [List.mem_range'_1] at hi
      rw [← f.X0,f.X_x 0 (by decide) i (by omega),ite_eq_right (by omega)]
    · exact Std.hom_zero s.A_mul (f.tail_mem g h)
  refine ⟨⟨f.x 0,us,?_,by rw [hu]; exact hp⟩,(congrArg (f.x 0 :: ·) hu).trans (f.list_succ 0 4).symm⟩
  rw [← f.X0,f.X_x 0 (by decide) 0 (by decide)]; rfl

/-! ### Suche und Rückführung -/

theorem goV_sound (T : ℕ → ℕ → Bool) (fin : List ℕ → Bool) (L : ℕ → ℕ) (hL : ∀ i ≤ 5, ∀ m < 2^i, L (2^i+m) = L (2^i) ^^^ L m) (k i : ℕ)
    (hi : i + k = 5) (hT : ∀ m, 0 < m → m < 32 → T m (L m) = true) (hlt : ∀ m < 32, L m < 32)
    (h : goV T fin k ((List.range (2^i)).map L) = true) : fin ((List.range 32).map L) = true := by
  induction k generalizing i with
  | zero => obtain rfl : i = 5 := by omega
            exact h
  | succ k ih =>
    have p : 2^(i+1) ≤ 2^5 := Nat.pow_le_pow_right (by decide) (by omega)
    have pp := Nat.two_pow_pos i
    rw [pow_succ] at p
    rw [goV] at h
    have h1 := List.all_eq_true.mp h (L (2^i)) (List.mem_range.mpr (hlt _ (by omega)))
    rw [Bool.or_eq_true] at h1
    have h2 : ((List.range ((List.range (2^i)).map L).length).all fun j =>
        T (((List.range (2^i)).map L).length + j) (L (2^i) ^^^ ((List.range (2^i)).map L).getD j 0)) = true := by
      rw [List.length_map,List.length_range]
      refine List.all_eq_true.mpr fun j hj => ?_
      have hj := List.mem_range.mp hj
      have : ((List.range (2^i)).map L).getD j 0 = L j := by simp [List.getD,hj]
      rw [this,← hL i (by omega) j hj]
      exact hT _ (by omega) (by omega)
    rw [h2] at h1
    have h3 := h1.resolve_left (by decide)
    refine ih (i+1) (by omega) ?_
    convert h3 using 2
    rw [pow_succ,Nat.mul_two,List.range_add,List.map_append,List.map_map,List.map_map]
    congr 1
    exact List.map_congr_left fun j hj => hL i (by omega) j (List.mem_range.mp hj)

theorem elim_sound (P : ℕ → Prop) (vs : List ℕ) (hs : ∀ t ∈ vs, ∀ v, P (v ^^^ t) → P v) (v : ℕ) (h : P (elim vs v)) : P v := by
  unfold elim at h
  induction vs generalizing v with
  | nil => exact h
  | cons t vs ih =>
    rw [List.forall_mem_cons] at hs
    rw [List.foldl_cons] at h
    have := ih hs.2 _ h
    split at this
    · exact hs.1 v this
    · exact this

theorem runV_sound (P : List ℕ → Prop) (gens : List Gen) (hs : ∀ g ∈ gens, ∀ cs, P (cs.map (applyBits (gcols g))) → P cs) (is cs : List ℕ)
    (h : P (runV gens cs is)) : P cs := by
  unfold runV at h
  induction is generalizing cs with
  | nil => exact h
  | cons i is ih =>
    rw [List.foldl_cons] at h
    have := ih _ h
    split at this
    · rename_i g hg; exact hs g (List.mem_of_getElem? hg) cs this
    · exact this

theorem runV_append (gens : List Gen) (as bs is : List ℕ) : runV gens (as ++ bs) is = runV gens as is ++ runV gens bs is := by
  unfold runV
  induction is generalizing as bs with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons,List.foldl_cons,List.foldl_cons]
    cases gens[i]? with
    | none => exact ih as bs
    | some g => simp only [List.map_append]; exact ih _ _

theorem runV_length (gens : List Gen) (as is : List ℕ) : (runV gens as is).length = as.length := by
  unfold runV
  induction is generalizing as with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons,ih]
    cases gens[i]? <;> simp

theorem bool_xor (x y : F) : S.bool (x+y) = (S.bool x ^^ S.bool y) := S.bool_add x y

theorem closed_squares {Q : Type} [Group Q] (K : Subgroup Q) (h : ∀ q : Q, q^2 ∈ K) : series Q 1 ≤ K := by
  rw [series_succ]
  refine sup_le ?_ (Subgroup.commutator_le.mpr fun x _ y _ => ?_)
  · rw [Subgroup.closure_le]; rintro _ ⟨q,_,rfl⟩; exact h q
  · have : ⁅x,y⁆ = x^2 * (x⁻¹*y)^2 * (y⁻¹)^2 := by simp only [commutatorElement_def,sq]; group
    rw [this]; exact mul_mem (mul_mem (h _) (h _)) (h _)

theorem low_five : ∀ n < 512, applyBits [1,2,4,8,16,0,0,0,0] n = n % 32 := by decide +kernel

theorem low_four : ∀ n < 512, applyBits [0,0,0,0,0,1,2,4,8] n = n >>> 5 := by decide +kernel

theorem tab_five : ∀ v < 1024, ∀ n < 32, (applyBits tabK v).testBit n =
    (((applyBits ((List.range 5).map fun j => (v >>> (2*j)) % 4) n).testBit 0 && n.testBit 1) ^^
      ((applyBits ((List.range 5).map fun j => (v >>> (2*j)) % 4) n).testBit 1 && n.testBit 0)) := by decide +kernel

section main

variable {Q : Type} [Group Q] {a : Base Q} {s : Std Q a.c} {y : Typ} {c : Bits}

/-- Lage von q in Q/Φ. -/
def cn (k : Chart s y c) (q : Q) : ℕ := num 5 fun i => S.bool (k.X i q)

/-- Lage in Φ. -/
def pn (k : Chart s y c) (w : Q) : ℕ := num 4 fun m => S.bool (if m = 3 then s.k w else k.W m w)

variable (k : Chart s y c)

theorem cn_mul (p q : Q) : cn k (p*q) = cn k p ^^^ cn k q := by
  unfold cn; rw [← num_xor]; congr 1; funext i; rw [k.X_mul,S.bool_add]

theorem cn_bit (q : Q) (i : ℕ) (hi : i < 5) : (cn k q).testBit i = S.bool (k.X i q) := by
  rw [cn,num_bit,decide_eq_true hi,Bool.true_and]

theorem cn_lt (q : Q) : cn k q < 32 := num_lt 5 _

theorem cn_phi {q : Q} (hq : q ∈ series Q 1) : cn k q = 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [cn,num_bit,Std.hom_zero (k.X_mul i) hq]; simp [S.bool]

theorem phi_cn {q : Q} (h : cn k q = 0) : q ∈ series Q 1 := by
  refine k.X_span q fun i hi => ?_
  have := cn_bit k q i hi
  rw [h,Nat.zero_testBit] at this
  exact S.bool_inj (this.symm.trans (by simp [S.bool]))

theorem vec_cn (q : Q) : vec (cn k q) = fun i : D => k.X i q := by
  funext i; rw [vec,cn_bit k q i i.isLt,S.to_field]

theorem pn_mul {p q : Q} (hp : p ∈ series Q 1) (hq : q ∈ series Q 1) : pn k (p*q) = pn k p ^^^ pn k q := by
  unfold pn; rw [← num_xor]; congr 1; funext m
  split
  · rw [s.k_mul _ hp _ hq,S.bool_add]
  · rw [k.W_mul m _ hp _ hq,S.bool_add]

variable {k}
variable {f : Frame s 5 3 (tabS y c) (tabP y c)} (hX : f.X = k.X) (hW : f.W = k.W)

include hX in
theorem cn_list : (f.list 0 5).map (cn k) = [1,2,4,8,16,0,0,0,0] := by
  have e : f.list 0 5 = [f.x 0,f.x 1,f.x 2,f.x 3,f.x 4,f.w 0,f.w 1,f.w 2,s.t] := rfl
  have hx (j : ℕ) (hj : j < 5) : cn k (f.x j) = 2^j := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [cn,num_bit,Nat.testBit_two_pow]
    by_cases hi : i < 5
    · rw [← hX,f.X_x i hi j hj,decide_eq_true hi]
      by_cases h : i = j
      · subst h; simp [S.bool]
      · simp [h,Ne.symm h,S.bool]
    · rw [decide_eq_false hi,decide_eq_false (by omega)]; rfl
  rw [e]
  simp only [List.map_cons,List.map_nil,hx 0 (by decide),hx 1 (by decide),hx 2 (by decide),hx 3 (by decide),hx 4 (by decide),
    cn_phi k (f.w_mem 0 (by decide)),cn_phi k (f.w_mem 1 (by decide)),cn_phi k (f.w_mem 2 (by decide)),cn_phi k s.t1]
  rfl

include hW in
theorem pn_list : [f.w 0,f.w 1,f.w 2,s.t].map (pn k) = [1,2,4,8] := by
  have hw (j : ℕ) (hj : j < 3) : pn k (f.w j) = 2^j := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [pn,num_bit,Nat.testBit_two_pow]
    by_cases hi : i < 4
    · by_cases h3 : i = 3
      · subst h3; rw [ite_eq_left rfl,f.k_w j hj]; simp [S.bool]; omega
      · rw [ite_eq_right h3,← hW,f.W_w i (by omega) j hj,decide_eq_true hi]
        by_cases h : i = j
        · subst h; simp [S.bool]
        · simp [h,Ne.symm h,S.bool]
    · rw [decide_eq_false hi,decide_eq_false (by omega)]; rfl
  have ht : pn k s.t = 8 := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [pn,num_bit,show 8 = 2^3 from rfl,Nat.testBit_two_pow]
    by_cases hi : i < 4
    · by_cases h3 : i = 3
      · subst h3; rw [ite_eq_left rfl,s.k_t]; simp [S.bool]
      · rw [ite_eq_right h3,k.W_t i (by omega),decide_eq_false (Ne.symm h3)]; simp [S.bool]
    · rw [decide_eq_false hi,decide_eq_false (by omega)]; rfl
  simp only [List.map_cons,List.map_nil,hw 0 (by decide),hw 1 (by decide),hw 2 (by decide),ht]; rfl

def cols (k : Chart s y c) (f : Frame s 5 3 (tabS y c) (tabP y c)) (σ : MulAut Q) : List ℕ :=
  [cn k (σ (f.x 0)),cn k (σ (f.x 1)),cn k (σ (f.x 2)),cn k (σ (f.x 3)),cn k (σ (f.x 4))]

theorem apply_five (g : ℕ → ℕ) (h0 : g 0 = 0) (hx : ∀ a b, g (a ^^^ b) = g a ^^^ g b) (n : ℕ) :
    g (applyBits [1,2,4,8,16,0,0,0,0] n) = applyBits [g 1,g 2,g 4,g 8,g 16,0,0,0,0] n := by
  rw [applyBits_map g h0 hx]; simp only [List.map_cons,List.map_nil,h0]

include hX in
/-- Eine additive Größe, die auf Φ verschwindet, ist durch die Werte auf x₀,…,x₄ bestimmt. -/
theorem on_frame (hp : Presents (rowR y c :: rowsU y c) (f.list 0 5)) (h : Q → ℕ) (hm : ∀ p q, h (p*q) = h p ^^^ h q)
    (hz : ∀ w ∈ series Q 1, h w = 0) (q : Q) :
    h q = applyBits [h (f.x 0),h (f.x 1),h (f.x 2),h (f.x 3),h (f.x 4)] (cn k q) := by
  obtain ⟨n,rfl⟩ := hp.exists_word_eq q
  have h1 := (nhom_word ⊤ (cn k) (fun p _ q _ => cn_mul k p q) (f.list 0 5) (fun _ _ => Subgroup.mem_top _) n).2
  have h2 := (nhom_word ⊤ h (fun p _ q _ => hm p q) (f.list 0 5) (fun _ _ => Subgroup.mem_top _) n).2
  rw [h2,h1,cn_list hX,apply_five _ (applyBits_zero' _) (applyBits_xor' _)]
  have e : f.list 0 5 = [f.x 0,f.x 1,f.x 2,f.x 3,f.x 4,f.w 0,f.w 1,f.w 2,s.t] := rfl
  rw [e]
  simp only [List.map_cons,List.map_nil,hz _ (f.w_mem 0 (by decide)),hz _ (f.w_mem 1 (by decide)),hz _ (f.w_mem 2 (by decide)),hz _ s.t1]
  congr 1
  simp [applyBits]

include hX in
/-- Ein Automorphismus wirkt auf Q/Φ durch seine Spalten. -/
theorem cn_aut (hp : Presents (rowR y c :: rowsU y c) (f.list 0 5)) (σ : MulAut Q) (q : Q) :
    cn k (σ q) = applyBits (cols k f σ) (cn k q) :=
  on_frame hX hp (fun q => cn k (σ q)) (fun p q => by rw [map_mul,cn_mul]) (fun w hw => cn_phi k ((Std.mem_iff σ 1 w).mpr hw)) q

theorem word_pow {G : Type} [Group G] (l : List G) (j : ℕ) (hj : j < l.length) : PC.word l (2^j) = l[j] := by
  have := word_shift_add l [] 0 j l.length rfl hj
  rw [List.append_nil,Nat.zero_shiftLeft,Nat.zero_add] at this
  exact this.trans (one_mul _)

/-! ### Verschiebungen um Φ -/

def shiftOf (σ : MulAut Q) (q : Q) : Q := σ q * q⁻¹

def shifts (k : Chart s y c) (f : Frame s 5 3 (tabS y c) (tabP y c)) (σ : MulAut Q) : List ℕ :=
  [pn k (shiftOf σ (f.x 0)),pn k (shiftOf σ (f.x 1)),pn k (shiftOf σ (f.x 2)),pn k (shiftOf σ (f.x 3)),pn k (shiftOf σ (f.x 4))]

theorem shift_mem {σ : MulAut Q} (h : ∀ q, cn k (σ q) = cn k q) (q : Q) : shiftOf σ q ∈ series Q 1 := by
  refine phi_cn k ?_
  have h1 : cn k q⁻¹ = cn k q := by
    have h2 := cn_mul k q q⁻¹
    rw [mul_inv_cancel,cn_phi k (one_mem _)] at h2
    have h3 := congrArg (cn k q ^^^ ·) h2
    simp only [← Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] at h3; exact h3.symm
  rw [shiftOf,cn_mul,h1,h,Nat.xor_self]

theorem shift_comp (σ τ : MulAut Q) (q : Q) : shiftOf (τ*σ) q = τ (shiftOf σ q) * shiftOf τ q := by
  unfold shiftOf; rw [map_mul,map_inv,MulAut.mul_apply]; group

theorem packK_xor {p q r : List ℕ} (h : ∀ j < 5, ∀ b < 2, (p.getD j 0).testBit b = ((q.getD j 0).testBit b ^^ (r.getD j 0).testBit b)) :
    packK p = packK q ^^^ packK r := by
  unfold packK
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor,num_bit,num_bit,num_bit]
  by_cases hi : i < 10
  · rw [decide_eq_true hi,Bool.true_and,Bool.true_and,Bool.true_and]; exact h _ (by omega) _ (by omega)
  · rw [decide_eq_false hi]; rfl

theorem pn_bit (w : Q) (m : ℕ) (hm : m < 4) : (pn k w).testBit m = S.bool (if m = 3 then s.k w else k.W m w) := by
  rw [pn,num_bit,decide_eq_true hm,Bool.true_and]

theorem pn_zero {w : Q} (hw : w ∈ series Q 1) (h : pn k w = 0) : w = 1 := by
  have hb (m) (hm : m < 4) := pn_bit (k := k) w m hm
  rw [h] at hb
  have z {x : F} (h : (0:ℕ).testBit 0 = S.bool x) : x = 0 := S.bool_inj (h.symm.trans (by simp [S.bool]))
  refine k.W_span w hw (fun m hm => z ?_) (z ?_)
  · have := hb m (by omega); rw [ite_eq_right (by omega)] at this; rw [← this]; simp
  · have := hb 3 (by decide); rw [ite_eq_left rfl] at this; rw [← this]; simp

theorem getD_five {T : Type} (g : ℕ → T) (z : T) (j : ℕ) (hj : j < 5) : [g 0,g 1,g 2,g 3,g 4].getD j z = g j := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem shifts_getD (σ : MulAut Q) (j : ℕ) (hj : j < 5) : (shifts k f σ).getD j 0 = pn k (shiftOf σ (f.x j)) :=
  getD_five (fun j => pn k (shiftOf σ (f.x j))) 0 j hj

theorem cols_one (hX : f.X = k.X) (hp : Presents (rowR y c :: rowsU y c) (f.list 0 5)) {σ : MulAut Q} (h : cols k f σ = one5) (q : Q) :
    cn k (σ q) = cn k q := by
  rw [cn_aut hX hp,h]
  have : ∀ n < 32, applyBits one5 n = n := by decide +kernel
  exact this _ (cn_lt k q)

/-- Wirkung auf Φ eines Automorphismus, der auf Q/Φ trivial ist. -/
theorem quiet (hX : f.X = k.X) (hp : Presents (rowR y c :: rowsU y c) (f.list 0 5)) {σ : MulAut Q} (hσ : ∀ q, a.c (σ q) = a.c q)
    (h : cols k f σ = one5) : ∃ u v l0 l1 l2 : F,
    (∀ w ∈ series Q 1, s.a (σ w) = s.a w) ∧ (∀ w ∈ series Q 1, s.b (σ w) = s.b w) ∧
    (∀ w ∈ series Q 1, k.W 2 (σ w) = u * s.a w + v * s.b w + k.W 2 w) ∧
    (∀ w ∈ series Q 1, s.k (σ w) = s.k w + (l0 * s.a w + l1 * s.b w + l2 * k.W 2 w)) := by
  obtain ⟨ε,u,v,l0,l1,l2,h1,_,h3,h4,h5,h6⟩ := s.transport k.toCoords σ hσ
  have e0 : ε = 0 := by
    have h7 := congrArg (fun n => n.testBit 1) (cols_one hX hp h s.z)
    rw [cn_bit k _ 1 (by decide),cn_bit k _ 1 (by decide),k.X1,k.X1] at h7
    have h8 := S.bool_inj h7
    rw [h1,s.A_z,mul_one] at h8
    exact left_eq_add.mp h8.symm
  refine ⟨u,v,l0,l1,l2,h3,fun w hw => ?_,h5,h6⟩
  rw [h4 w hw,e0,zero_mul,add_zero]

theorem pack_comp (hX : f.X = k.X) (hp : Presents (rowR y c :: rowsU y c) (f.list 0 5)) {σ τ : MulAut Q}
    (hτ : ∀ q, a.c (τ q) = a.c q) (h : cols k f σ = one5) (h' : cols k f τ = one5) :
    packK (shifts k f (τ*σ)) = packK (shifts k f σ) ^^^ packK (shifts k f τ) := by
  obtain ⟨u,v,l0,l1,l2,h1,h2,h3,h4⟩ := quiet hX hp hτ h'
  refine packK_xor fun j hj b hb => ?_
  rw [shifts_getD _ j hj,shifts_getD _ j hj,shifts_getD _ j hj,shift_comp]
  have m1 := shift_mem (k := k) (cols_one hX hp h) (f.x j)
  have m2 := shift_mem (k := k) (cols_one hX hp h') (f.x j)
  have m3 := (Std.mem_iff τ 1 _).mpr m1
  rw [pn_mul k m3 m2,Nat.testBit_xor]
  congr 1
  rw [pn_bit _ b (by omega),pn_bit _ b (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  have : b = 0 ∨ b = 1 := by omega
  rcases this with rfl | rfl
  · rw [k.W0 _ m3,k.W0 _ m1,h1 _ m1]
  · rw [k.W1 _ m3,k.W1 _ m1,h2 _ m1]

theorem packK_zero {ps : List ℕ} (h : packK ps = 0) (j : ℕ) (hj : j < 5) (b : ℕ) (hb : b < 2) : (ps.getD j 0).testBit b = false := by
  have h1 := num_bit 10 (fun i => (ps.getD (i/2) 0).testBit (i%2)) (2*j+b)
  change (packK ps).testBit _ = _ at h1
  rw [h,Nat.zero_testBit,decide_eq_true (by omega),Bool.true_and] at h1
  rw [show (2*j+b)/2 = j by omega,show (2*j+b)%2 = b by omega] at h1
  exact h1.symm

theorem packR_comp (hX : f.X = k.X) (hp : Presents (rowR y c :: rowsU y c) (f.list 0 5)) {σ τ : MulAut Q}
    (hτ : ∀ q, a.c (τ q) = a.c q) (h : cols k f σ = one5) (h' : cols k f τ = one5) (h0 : packK (shifts k f σ) = 0)
    (hw : τ (f.w 2) = f.w 2) (hW : f.W = k.W) :
    packK ((shifts k f (τ*σ)).map (· >>> 2)) = packK ((shifts k f σ).map (· >>> 2)) ^^^ packK ((shifts k f τ).map (· >>> 2)) := by
  obtain ⟨u,v,l0,l1,l2,h1,h2,h3,h4⟩ := quiet hX hp hτ h'
  have wm := f.w_mem 2 (by decide)
  have wa : s.a (f.w 2) = 0 := by rw [← f.W0 _ wm,f.W_w 0 (by decide) 2 (by decide)]; rfl
  have wb : s.b (f.w 2) = 0 := by rw [← f.W1 _ wm,f.W_w 1 (by decide) 2 (by decide)]; rfl
  have wc : k.W 2 (f.w 2) = 1 := by rw [← hW,f.W_w 2 (by decide) 2 (by decide)]; rfl
  have l0' : l2 = 0 := by
    have := h4 _ wm
    rw [hw,wa,wb,wc,mul_zero,mul_zero,zero_add,zero_add,mul_one] at this
    exact left_eq_add.mp this
  have sh (ps : List ℕ) (j b : ℕ) : ((ps.map (· >>> 2)).getD j 0).testBit b = (ps.getD j 0).testBit (2+b) := by
    simp only [List.getD,List.getElem?_map]
    cases ps[j]? <;> simp [Nat.testBit_shiftRight]
  refine packK_xor fun j hj b hb => ?_
  rw [sh,sh,sh,shifts_getD _ j hj,shifts_getD _ j hj,shifts_getD _ j hj,shift_comp]
  have m1 := shift_mem (k := k) (cols_one hX hp h) (f.x j)
  have m2 := shift_mem (k := k) (cols_one hX hp h') (f.x j)
  have m3 := (Std.mem_iff τ 1 _).mpr m1
  have za : s.a (shiftOf σ (f.x j)) = 0 := by
    have := packK_zero h0 j hj 0 (by decide)
    rw [shifts_getD _ j hj,pn_bit _ 0 (by decide),ite_eq_right (by decide),k.W0 _ m1] at this
    exact S.bool_inj (this.trans (by simp [S.bool]))
  have zb : s.b (shiftOf σ (f.x j)) = 0 := by
    have := packK_zero h0 j hj 1 (by decide)
    rw [shifts_getD _ j hj,pn_bit _ 1 (by decide),ite_eq_right (by decide),k.W1 _ m1] at this
    exact S.bool_inj (this.trans (by simp [S.bool]))
  rw [pn_mul k m3 m2,Nat.testBit_xor]
  congr 1
  rw [pn_bit _ (2+b) (by omega),pn_bit _ (2+b) (by omega)]
  have : b = 0 ∨ b = 1 := by omega
  rcases this with rfl | rfl
  · rw [ite_eq_right (by decide),ite_eq_right (by decide)]
    exact congrArg S.bool ((h3 _ m1).trans (by rw [za,zb]; ring))
  · rw [ite_eq_left rfl,ite_eq_left rfl,h4 _ m1,za,zb,l0']; congr 1; ring

/-- a- und b-Anteil der Verschiebung. -/
def abOf (s : Std Q a.c) (σ : MulAut Q) (q : Q) : ℕ := num 2 fun i => S.bool (if i = 0 then s.a (shiftOf σ q) else s.b (shiftOf σ q))

theorem ab_eq (hX : f.X = k.X) (hp : Presents (rowR y c :: rowsU y c) (f.list 0 5)) {σ : MulAut Q} (hσ : ∀ q, a.c (σ q) = a.c q)
    (h : cols k f σ = one5) (q : Q) :
    abOf s σ q = applyBits ((List.range 5).map fun j => (packK (shifts k f σ) >>> (2*j)) % 4) (cn k q) := by
  obtain ⟨u,v,l0,l1,l2,h1,h2,h3,h4⟩ := quiet hX hp hσ h
  have hm := shift_mem (k := k) (cols_one hX hp h)
  let ab := abOf s σ
  have e (p q : Q) : shiftOf σ (p*q) = shiftOf σ p * (p * shiftOf σ q * p⁻¹) := by unfold shiftOf; rw [map_mul]; group
  have ab_mul (p q : Q) : ab (p*q) = ab p ^^^ ab q := by
    change num 2 _ = num 2 _ ^^^ num 2 _
    rw [← num_xor]; congr 1; funext i
    have m := Std.conj_mem' (hm q) p
    split
    · rw [e,s.a_mul _ (hm p) _ m,s.conj_other s.a_mul s.a_t (hm q),S.bool_add]
    · rw [e,s.b_mul _ (hm p) _ m,s.conj_other s.b_mul s.b_t (hm q),S.bool_add]
  have ab_phi (w : Q) (hw : w ∈ series Q 1) : ab w = 0 := by
    have hi : w⁻¹ = w := inv_eq_of_mul_eq_one_left (by rw [← sq]; exact s.sq_one w hw)
    have m := (Std.mem_iff σ 1 w).mpr hw
    refine Nat.eq_of_testBit_eq fun i => ?_
    have z1 : s.a (shiftOf σ w) = 0 := by rw [shiftOf,hi,s.a_mul _ m _ hw,h1 w hw]; exact dbl _
    have z2 : s.b (shiftOf σ w) = 0 := by rw [shiftOf,hi,s.b_mul _ m _ hw,h2 w hw]; exact dbl _
    change (num 2 _).testBit i = _
    rw [num_bit,z1,z2]; simp [S.bool]
  set K := packK (shifts k f σ) with hK
  have abx (j : ℕ) (hj : j < 5) : ab (f.x j) = (K >>> (2*j)) % 4 := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    change (num 2 _).testBit i = _
    rw [num_bit,show 4 = 2^2 from rfl,Nat.testBit_mod_two_pow]
    by_cases hi : i < 2
    · rw [decide_eq_true hi,Bool.true_and,Bool.true_and,Nat.testBit_shiftRight,hK,packK,num_bit,decide_eq_true (by omega),Bool.true_and,
        show (2*j+i)/2 = j by omega,show (2*j+i)%2 = i by omega,shifts_getD _ j hj,pn_bit _ i (by omega)]
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · rw [ite_eq_left rfl,ite_eq_right (by decide),k.W0 _ (hm _)]
      · rw [ite_eq_right (by decide),ite_eq_right (by decide),k.W1 _ (hm _)]
    · rw [decide_eq_false hi]; rfl
  change ab q = _
  rw [on_frame hX hp ab ab_mul ab_phi q,abx 0 (by decide),abx 1 (by decide),abx 2 (by decide),abx 3 (by decide),abx 4 (by decide)]
  rfl

/-- Welche Verschiebungen modulo ⟨w₂,t⟩ vorkommen können. -/
theorem allowed (hX : f.X = k.X) (hp : Presents (rowR y c :: rowsU y c) (f.list 0 5)) {σ : MulAut Q} (hσ : ∀ q, a.c (σ q) = a.c q)
    (h : cols k f σ = one5) :
    ((List.range 8).map (applyBits [tabCA y,tabCB y,tabV c])).contains (applyBits tabK (packK (shifts k f σ))) = true := by
  obtain ⟨u,v,l0,l1,l2,h1,h2,h3,h4⟩ := quiet hX hp hσ h
  have hm := shift_mem (k := k) (cols_one hX hp h)
  set K := packK (shifts k f σ) with hK
  have hKlt : K < 1024 := num_lt 10 _
  let ab := abOf s σ
  have abq (q : Q) : ab q = applyBits ((List.range 5).map fun j => (K >>> (2*j)) % 4) (cn k q) := ab_eq hX hp hσ h q
  -- die Identität der Formen
  have form_eq (q : Q) : s.a (shiftOf σ q) * s.B q + s.b (shiftOf σ q) * a.c q =
      l0 * (s.C q * a.c q) + l1 * (s.C q * s.B q) + l2 * k.W 2 (q^2) := by
    have hq : σ q = q * (q⁻¹ * shiftOf σ q * q⁻¹⁻¹) := by unfold shiftOf; group
    have m := Std.conj_mem' (hm q) q⁻¹
    have e1 := s.k_shift q m
    rw [← hq,s.conj_other s.a_mul s.a_t (hm q),s.conj_other s.b_mul s.b_t (hm q),← map_pow,h4 _ (p1 q),s.a_sq,s.b_sq] at e1
    exact (add_left_cancel e1).symm
  rw [List.contains_iff_mem]
  refine List.mem_map.mpr ⟨num 3 fun i => S.bool (if i = 0 then l0 else if i = 1 then l1 else l2),List.mem_range.mpr (num_lt 3 _),?_⟩
  have lt1 : ∀ v < 1024, applyBits tabK v < 2^32 := by decide +kernel
  have lt2 : ∀ y : Typ, ∀ b : Bool, (if b then tabCA y else 0) < 2^32 ∧ (if b then tabCB y else 0) < 2^32 := by decide +kernel
  have lt3 : tabV c < 2^32 := by
    refine applyBits_low monTab 32 ?_ c.val (lt_trans c.isLt (by decide))
    decide +kernel
  set N := num 3 fun i => S.bool (if i = 0 then l0 else if i = 1 then l1 else l2)
  have n0 : N.testBit 0 = S.bool l0 := by rw [num_bit]; rfl
  have n1 : N.testBit 1 = S.bool l1 := by rw [num_bit]; rfl
  have n2 : N.testBit 2 = S.bool l2 := by rw [num_bit]; rfl
  have hN : applyBits [tabCA y,tabCB y,tabV c] N = (if S.bool l0 then tabCA y else 0) ^^^ ((if S.bool l1 then tabCB y else 0) ^^^ (if S.bool l2 then tabV c else 0)) := by
    simp only [applyBits,Nat.testBit_shiftRight,Nat.add_zero]
    rw [n0,n1,show 1 + (1 + 0) = 2 from rfl] <;> try rw [n2,Nat.xor_zero]
  rw [hN]
  refine Nat.eq_of_testBit_eq fun n => ?_
  by_cases hn : n < 32
  · -- ein q in der Lage n
    obtain ⟨q,hq⟩ : ∃ q, cn k q = n := by
      obtain ⟨q,hq⟩ := k.X_sur fun i => field (n.testBit i)
      refine ⟨q,Nat.eq_of_testBit_eq fun i => ?_⟩
      by_cases hi : i < 5
      · rw [cn_bit k q i hi,hq i hi,S.to_bool]
      · rw [cn,num_bit,decide_eq_false hi,Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (not_lt.mp hi) : 2^5 ≤ 2^i))]; rfl
    rw [tab_five K hKlt n hn,← hq,← abq]
    have b0 : (ab q).testBit 0 = S.bool (s.a (shiftOf σ q)) := by change (num 2 _).testBit 0 = _; rw [num_bit]; rfl
    have b1 : (ab q).testBit 1 = S.bool (s.b (shiftOf σ q)) := by change (num 2 _).testBit 1 = _; rw [num_bit]; rfl
    rw [b0,b1,cn_bit k q 0 (by decide),cn_bit k q 1 (by decide),k.X0,k.X1,← S.bool_mul,← S.bool_mul,← S.bool_add,form_eq,S.bool_add,S.bool_add,
      S.bool_mul l0,S.bool_mul l1,S.bool_mul l2,Nat.testBit_xor,Nat.testBit_xor]
    have t1 : (tabCA y).testBit (cn k q) = S.bool (s.C q * a.c q) := by
      rw [tabCA,num_bit,decide_eq_true (cn_lt k q),Bool.true_and,vec_cn,← k.hC,← k.X0]; rfl
    have t2 : (tabCB y).testBit (cn k q) = S.bool (s.C q * s.B q) := by
      rw [tabCB,num_bit,decide_eq_true (cn_lt k q),Bool.true_and,vec_cn,← k.hC,← k.X1]; rfl
    have t3 : (tabV c).testBit (cn k q) = S.bool (k.W 2 (q^2)) := by
      rw [tabV_bit c _ (cn_lt k q),vec_cn,k.hc]
    rw [← t1,← t2,← t3,Bool.xor_assoc]
    cases S.bool l0 <;> cases S.bool l1 <;> cases S.bool l2 <;> simp
  · have hp32 : 2^32 ≤ 2^n := Nat.pow_le_pow_right (by decide) (not_lt.mp hn)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt1 K hKlt) hp32)]
    refine Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.xor_lt_two_pow (lt2 y _).1 (Nat.xor_lt_two_pow (lt2 y _).2 ?_)) hp32)
    split
    · exact lt3
    · decide

/-! ### Hauptsatz -/

theorem same_on {σ : MulAut Q} (hσ : ∀ q, a.c (σ q) = a.c q) (hX : f.X = k.X) (hp : Presents (rowR y c :: rowsU y c) (f.list 0 5))
    (h : cols k f σ = one5) (h0 : packK (shifts k f σ) = 0) (h1 : packK ((shifts k f σ).map (· >>> 2)) = 0) : σ = 1 := by
  have hc := cols_one hX hp h
  have fx (j : ℕ) (hj : j < 5) : σ (f.x j) = f.x j := by
    have m := shift_mem (k := k) hc (f.x j)
    have z : pn k (shiftOf σ (f.x j)) = 0 := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.zero_testBit]
      by_cases hi : i < 2
      · rw [← shifts_getD σ j hj]; exact packK_zero h0 j hj i hi
      by_cases hi' : i < 4
      · have := packK_zero h1 j hj (i-2) (by omega)
        have e : ((shifts k f σ).map (· >>> 2)).getD j 0 = pn k (shiftOf σ (f.x j)) >>> 2 :=
          getD_five (fun j => pn k (shiftOf σ (f.x j)) >>> 2) 0 j hj
        rw [e,Nat.testBit_shiftRight,show 2+(i-2) = i by omega] at this; exact this
      · rw [pn,num_bit,decide_eq_false hi']; rfl
    exact mul_inv_eq_one.mp (pn_zero m z)
  let K : Subgroup Q := {
    carrier := {q | σ q = q}
    one_mem' := map_one σ
    mul_mem' := fun {p q} hp hq => (map_mul σ p q).trans (congrArg₂ (·*·) hp hq)
    inv_mem' := fun {q} hq => (map_inv σ q).trans (congrArg (·⁻¹) hq) }
  -- a und b verschwinden auf allen Verschiebungen, also bleiben Quadrate fest
  have ab (q : Q) : abOf s σ q = 0 := by
    rw [ab_eq hX hp hσ h q,h0]
    simp [applyBits,List.range_succ]
  have sqs (q : Q) : q^2 ∈ K := by
    have m := shift_mem (k := k) hc q
    have za : s.a (shiftOf σ q) = 0 := by
      have := congrArg (fun n => n.testBit 0) (ab q)
      simp only [abOf,num_bit] at this
      exact S.bool_inj (this.trans (by simp [S.bool]))
    have zb : s.b (shiftOf σ q) = 0 := by
      have := congrArg (fun n => n.testBit 1) (ab q)
      simp only [abOf,num_bit] at this
      exact S.bool_inj (this.trans (by simp [S.bool]))
    have hcm : ⁅shiftOf σ q,q⁆ = 1 := by rw [s.act _ m,za,zb]; simp
    have hcm := commutatorElement_eq_one_iff_mul_comm.mp hcm
    have hq : σ q = shiftOf σ q * q := by unfold shiftOf; group
    change σ (q^2) = q^2
    have h2 := s.sq_one _ m
    rw [map_pow,hq,sq,mul_assoc,← mul_assoc q,← hcm,← mul_assoc,← mul_assoc,← sq,h2,one_mul,← sq]
  have hP := closed_squares K sqs
  refine MulEquiv.ext fun q => ?_
  obtain ⟨n,rfl⟩ := hp.exists_word_eq q
  refine (nhom_word K (fun _ => 0) (fun _ _ _ _ => (Nat.xor_self 0).symm) (f.list 0 5) (fun g hg => ?_) n).1
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range'_1] at hi; exact fx i (by omega)
  · exact hP (f.tail_mem g h)

theorem cons_of {l : List ℕ} {n : ℕ} (h : l.length = n+1) : ∃ i t, l = i::t ∧ t.length = n := by
  cases l with
  | nil => simp at h
  | cons i t => exact ⟨i,t,rfl,by simpa using h⟩

/-- Bilder der Erzeuger unter einem geprüften Automorphismus. -/
theorem gen_data (hX : f.X = k.X) (hW : f.W = k.W) {g : Gen} {bs : List ℕ} {m : ℕ} (hb : Bounded (rowR y c :: rowsU y c))
    (hg : g.ok (rowR y c) (rowsU y c) bs m = true) {τ : MulAut Q}
    (hτ : ∀ n, τ (PC.word (f.list 0 5) n) = PC.word (substW (f.list 0 5) g.img) n) :
    cols k f τ = gcols g ∧ (gcols g = one5 → shifts k f τ = gshift g) ∧ (g.img.getD 7 0 = 128 → τ (f.w 2) = f.w 2) := by
  have hlen : (rowR y c :: rowsU y c).length = 9 := rfl
  simp only [Gen.ok,quickMap,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hg
  have hl : g.img.length = 9 := hg.1.1.1.1.1.1.1.2
  have hlt : ∀ i ∈ g.img, i < 512 := fun i hi => by
    have := hg.1.1.1.1.1.1.1.1.1.1 i hi
    rw [hlen] at this; exact lt_of_lt_of_eq this (by decide)
  have ll : (f.list 0 5).length = 9 := rfl
  have hj (j : ℕ) (hj : j < 9) : τ ((f.list 0 5)[j]) = PC.word (f.list 0 5) (g.img.getD j 0) := by
    have := hτ (2^j)
    rw [word_pow _ j (by rw [ll]; exact hj),word_pow _ j (by rw [substW,List.length_map,hl]; exact hj)] at this
    refine this.trans ?_
    simp [substW,List.getD,List.getElem?_eq_getElem (show j < g.img.length by omega)]
  obtain ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,he⟩ : ∃ i0 i1 i2 i3 i4 i5 i6 i7 i8, g.img = [i0,i1,i2,i3,i4,i5,i6,i7,i8] := by
    obtain ⟨i0,l,e0,h⟩ := cons_of hl
    obtain ⟨i1,l,e1,h⟩ := cons_of h
    obtain ⟨i2,l,e2,h⟩ := cons_of h
    obtain ⟨i3,l,e3,h⟩ := cons_of h
    obtain ⟨i4,l,e4,h⟩ := cons_of h
    obtain ⟨i5,l,e5,h⟩ := cons_of h
    obtain ⟨i6,l,e6,h⟩ := cons_of h
    obtain ⟨i7,l,e7,h⟩ := cons_of h
    obtain ⟨i8,l,e8,h⟩ := cons_of h
    have e9 := List.length_eq_zero_iff.mp h
    exact ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,by rw [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9]⟩
  rw [he] at hlt hj
  have hcn (n : ℕ) (hn : n < 512) : cn k (PC.word (f.list 0 5) n) = n % 32 := by
    rw [(nhom_word ⊤ (cn k) (fun p _ q _ => cn_mul k p q) (f.list 0 5) (fun _ _ => Subgroup.mem_top _) n).2,cn_list hX,low_five n hn]
  have l0 := hlt i0 (by simp); have l1 := hlt i1 (by simp); have l2 := hlt i2 (by simp)
  have l3 := hlt i3 (by simp); have l4 := hlt i4 (by simp)
  have j0 : τ (f.x 0) = PC.word (f.list 0 5) i0 := hj 0 (by decide)
  have j1 : τ (f.x 1) = PC.word (f.list 0 5) i1 := hj 1 (by decide)
  have j2 : τ (f.x 2) = PC.word (f.list 0 5) i2 := hj 2 (by decide)
  have j3 : τ (f.x 3) = PC.word (f.list 0 5) i3 := hj 3 (by decide)
  have j4 : τ (f.x 4) = PC.word (f.list 0 5) i4 := hj 4 (by decide)
  refine ⟨?_,fun h => ?_,fun h => ?_⟩
  · rw [cols,j0,j1,j2,j3,j4,hcn _ l0,hcn _ l1,hcn _ l2,hcn _ l3,hcn _ l4,gcols,he]; rfl
  · have h : [i0%32,i1%32,i2%32,i3%32,i4%32] = [1,2,4,8,16] := by rw [gcols,he] at h; exact h
    simp only [List.cons.injEq,and_true] at h
    obtain ⟨m0,m1,m2,m3,m4⟩ := h
    have key (j i : ℕ) (hj : j < 5) (hi : i < 512) (hm : i % 32 = 2^j) (ht : τ (f.x j) = PC.word (f.list 0 5) i) :
        pn k (shiftOf τ (f.x j)) = i >>> 5 := by
      have e : i = (i >>> 5) <<< 5 + 2^j := by rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,← hm]; omega
      have e2 := word_shift_add ((List.range' 0 5).map f.x) [f.w 0,f.w 1,f.w 2,s.t] (i>>>5) j 5 rfl hj
      rw [← e] at e2
      have e3 : ((List.range' 0 5).map f.x)[j] = f.x j := by
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [e3] at e2
      have e4 : shiftOf τ (f.x j) = PC.word [f.w 0,f.w 1,f.w 2,s.t] (i>>>5) := by
        rw [shiftOf,ht]; exact mul_inv_eq_of_eq_mul e2
      rw [e4,(nhom_word (series Q 1) (pn k) (fun p hp q hq => pn_mul k hp hq) [f.w 0,f.w 1,f.w 2,s.t] (fun g hg => f.tail_mem g hg) _).2,pn_list hW]
      have : ∀ n < 16, applyBits [1,2,4,8] n = n := by decide +kernel
      exact this _ (by rw [Nat.shiftRight_eq_div_pow]; omega)
    rw [shifts,key 0 i0 (by decide) l0 m0 j0,key 1 i1 (by decide) l1 m1 j1,key 2 i2 (by decide) l2 m2 j2,key 3 i3 (by decide) l3 m3 j3,
      key 4 i4 (by decide) l4 m4 j4,gshift,he]; rfl
  · have h7 : i7 = 128 := by rw [he] at h; exact h
    have j7 : τ (f.w 2) = PC.word (f.list 0 5) i7 := hj 7 (by decide)
    rw [j7,h7]; exact word_pow (f.list 0 5) 7 (by rw [ll]; decide)

/-- Notwendige Bedingungen an die Wirkung auf Q/Φ. -/
theorem need (hX : f.X = k.X) (hp : Presents (rowR y c :: rowsU y c) (f.list 0 5)) {gens : List Gen} {lv : List (ℕ × List (List ℕ))}
    {σ : MulAut Q} (hσ : ∀ q, a.c (σ q) = a.c q) (hV : checkV y c gens lv = true) :
    ∃ T : ℕ → ℕ → Bool, (∀ n, 0 < n → n < 32 → T n (applyBits (cols k f σ) n) = true) ∧
      ∀ j < 5, ∀ n < 32, levelV T gens (lv.getD j (0,[])).2 j n = true := by
  obtain ⟨ε,u,v,_,_,_,h1,h2,_,_,h5,_⟩ := s.transport k.toCoords σ hσ
  have hV2 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hV (S.bool ε) (by cases S.bool ε <;> simp))
    (S.bool u) (by cases S.bool u <;> simp)) (S.bool v) (by cases S.bool v <;> simp)
  refine ⟨_,fun n hn hn' => ?_,fun j hj n hn => List.all_eq_true.mp (List.all_eq_true.mp hV2 j (List.mem_range.mpr hj)) n (List.mem_range.mpr hn)⟩
  obtain ⟨q,hq⟩ : ∃ q, cn k q = n := by
    obtain ⟨q,hq⟩ := k.X_sur fun i => field (n.testBit i)
    refine ⟨q,Nat.eq_of_testBit_eq fun i => ?_⟩
    by_cases hi : i < 5
    · rw [cn_bit k q i hi,hq i hi,S.to_bool]
    · rw [cn,num_bit,decide_eq_false hi,Nat.testBit_lt_two_pow (lt_of_lt_of_le hn' (Nat.pow_le_pow_right (by decide) (not_lt.mp hi) : 2^5 ≤ 2^i))]; rfl
  have hLq : applyBits (cols k f σ) n = cn k (σ q) := by rw [cn_aut hX hp,hq]
  rw [hLq,← hq]
  have t1 : (tabCA y).testBit (cn k q) = S.bool (s.C q * a.c q) := by
    rw [tabCA,num_bit,decide_eq_true (cn_lt k q),Bool.true_and,vec_cn,← k.hC,← k.X0]; rfl
  have t2 : (tabCB y).testBit (cn k q) = S.bool (s.C q * s.B q) := by
    rw [tabCB,num_bit,decide_eq_true (cn_lt k q),Bool.true_and,vec_cn,← k.hC,← k.X1]; rfl
  have t3 (q) : (tabV c).testBit (cn k q) = S.bool (k.W 2 (q^2)) := by rw [tabV_bit c _ (cn_lt k q),vec_cn,k.hc]
  have t4 (q) : (tabC y).testBit (cn k q) = S.bool (s.C q) := by
    rw [tabC,num_bit,decide_eq_true (cn_lt k q),Bool.true_and,vec_cn,← k.hC]
  simp only [fitV,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · rw [t3,← map_pow,h5 _ (p1 q),s.a_sq,s.b_sq,Nat.testBit_xor,Nat.testBit_xor,t3,S.bool_add,S.bool_add,S.bool_mul u,S.bool_mul v,← t1,← t2]
    cases S.bool u <;> cases S.bool v <;> simp [Bool.xor_comm]
  · rw [cn_bit k _ 0 (by decide),cn_bit k _ 0 (by decide),k.X0,k.X0,hσ]
  · rw [cn_bit k _ 1 (by decide),cn_bit k _ 1 (by decide),cn_bit k _ 0 (by decide),k.X0,k.X1,k.X1,h1,S.bool_add,S.bool_mul]
  · rw [t4,t4,h2]
  · intro h
    have h6 := (Std.mem_iff σ 1 q).mp (phi_cn k h)
    rw [cn_phi k h6] at hq; omega

/-- Jeder Automorphismus, der A erhält, lässt die Bahnen der Masken fest. -/
theorem full (hX : f.X = k.X) (hW : f.W = k.W) {T : Site a (rowR y c) (rowsU y c)}
    (hS : T.x :: T.us.map Subtype.val = f.list 0 5) (hb : Bounded (rowR y c :: rowsU y c)) {bs pv : List ℕ} {m : ℕ} {gs : List Word}
    (B : Basis (rowsU y c) bs pv) {gens : List Gen} {lv : List (ℕ × List (List ℕ))}
    (hg : ∀ g ∈ gens, g.ok (rowR y c) (rowsU y c) bs m = true) (hm : ∀ g ∈ gens, g.word = [] ∨ g.word ∈ gs)
    (ha : autoOK y c gens lv = true) (σ : MulAut Q) (hσ : ∀ q, a.c (σ q) = a.c q) : Good pv m gs T σ := by
  have hp : Presents (rowR y c :: rowsU y c) (f.list 0 5) := hS ▸ T.pres
  have hG (g) (h : g ∈ gens) : ∃ τ : MulAut Q, Good pv m gs T τ ∧ (∀ q, a.c (τ q) = a.c q) ∧
      cols k f τ = gcols g ∧ (gcols g = one5 → shifts k f τ = gshift g) ∧ (g.img.getD 7 0 = 128 → τ (f.w 2) = f.w 2) := by
    obtain ⟨τ,h1,h2⟩ := Good.gen (hg g h) hb B (hm g h) T
    rw [hS] at h2
    exact ⟨τ,h1,h1.choose,gen_data hX hW hb (hg g h) h2⟩
  have back {σ τ : MulAut Q} (h1 : Good pv m gs T τ) (h2 : Good pv m gs T (τ*σ)) : Good pv m gs T σ := by
    have := (h1.inv hb).mul hb h2
    rwa [inv_mul_cancel_left] at this
  have pre {σ τ : MulAut Q} (h1 : ∀ q, a.c (σ q) = a.c q) (h2 : ∀ q, a.c (τ q) = a.c q) : ∀ q, a.c ((τ*σ) q) = a.c q :=
    fun q => (h2 _).trans (h1 q)
  have colm (σ τ : MulAut Q) : cols k f (τ*σ) = (cols k f σ).map (applyBits (cols k f τ)) := by
    simp only [cols,List.map_cons,List.map_nil]
    exact congrArg₂ _ (cn_aut hX hp τ _) (congrArg₂ _ (cn_aut hX hp τ _) (congrArg₂ _ (cn_aut hX hp τ _)
      (congrArg₂ _ (cn_aut hX hp τ _) (congrArg₂ _ (cn_aut hX hp τ _) rfl))))
  have one_one : one5.map (applyBits one5) = one5 := by decide +kernel
  simp only [autoOK,Bool.and_eq_true] at ha
  obtain ⟨⟨_,hV⟩,hK⟩ := ha
  simp only [checkK,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at hK
  obtain ⟨hK1,hK2⟩ := hK
  -- Stufe R
  have PR : ∀ v, elim (gensR gens) v = 0 → ∀ σ : MulAut Q, (∀ q, a.c (σ q) = a.c q) → cols k f σ = one5 → packK (shifts k f σ) = 0 →
      packK ((shifts k f σ).map (· >>> 2)) = v → Good pv m gs T σ := by
    intro v hv
    refine elim_sound (fun v => ∀ σ : MulAut Q, (∀ q, a.c (σ q) = a.c q) → cols k f σ = one5 → packK (shifts k f σ) = 0 →
      packK ((shifts k f σ).map (· >>> 2)) = v → Good pv m gs T σ) (gensR gens) ?_ v ?_
    · intro t ht v hP σ h1 h2 h3 h4
      obtain ⟨g,hg',rfl⟩ := List.mem_map.mp ht
      simp only [List.mem_filter,Bool.and_eq_true,beq_iff_eq] at hg'
      obtain ⟨g1,⟨g2,g3⟩,g4⟩ := hg'
      obtain ⟨τ,t1,t2,t3,t4,t5⟩ := hG g g1
      rw [g2] at t3
      refine back t1 (hP (τ*σ) (pre h1 t2) (by rw [colm,h2,t3,one_one]) ?_ ?_)
      · rw [pack_comp hX hp t2 h2 t3,h3,t4 g2,g4]; rfl
      · rw [packR_comp hX hp t2 h2 t3 h3 (t5 g3) hW,h4,t4 g2]
    · intro σ h1 h2 h3 h4
      rw [hv] at h4
      rw [same_on h1 hX hp h2 h3 h4]; exact Good.one hb T
  -- Stufe K
  have PK : ∀ σ : MulAut Q, (∀ q, a.c (σ q) = a.c q) → cols k f σ = one5 → Good pv m gs T σ := by
    have := fun v (hv : elim (gensK gens) v = 0) => elim_sound (fun v => ∀ σ : MulAut Q, (∀ q, a.c (σ q) = a.c q) → cols k f σ = one5 →
        packK (shifts k f σ) = v → Good pv m gs T σ) (gensK gens) (by
      intro t ht v hP σ h1 h2 h3
      obtain ⟨g,hg',rfl⟩ := List.mem_map.mp ht
      simp only [List.mem_filter,beq_iff_eq] at hg'
      obtain ⟨g1,g2⟩ := hg'
      obtain ⟨τ,t1,t2,t3,t4,t5⟩ := hG g g1
      rw [g2] at t3
      refine back t1 (hP (τ*σ) (pre h1 t2) (by rw [colm,h2,t3,one_one]) ?_)
      rw [pack_comp hX hp t2 h2 t3,h3,t4 g2]) v (by
      intro σ h1 h2 h3
      rw [hv] at h3
      exact PR _ (hK2 _ (num_lt 10 _)) σ h1 h2 h3 rfl)
    intro σ h1 h2
    have hal := allowed hX hp h1 h2
    refine this _ ?_ σ h1 h2 rfl
    refine (hK1 (packK (shifts k f σ)) (num_lt 10 _)).resolve_left ?_
    rw [hal]; decide
  -- Stufe V
  have PV : ∀ r j, j + r = 5 → ∀ σ : MulAut Q, (∀ q, a.c (σ q) = a.c q) → (cols k f σ).take j = (List.range j).map (2^·) → Good pv m gs T σ := by
    intro r
    induction r with
    | zero =>
      intro j hj σ h1 h2
      obtain rfl : j = 5 := hj
      exact PK σ h1 h2
    | succ r ih =>
      intro j hj σ h1 h2
      obtain ⟨T0,hT,hck⟩ := need hX hp h1 hV
      have hjl : j < (cols k f σ).length := by change j < 5; omega
      have t1 : (cols k f σ).take (j+1) = (List.range j).map (2^·) ++ [(cols k f σ)[j]] := by rw [List.take_succ_eq_append_getElem hjl,h2]
      set n := (cols k f σ)[j] with hn
      let L (i : ℕ) := applyBits (cols k f σ) i
      have hcl : ∀ m < 32, L m < 32 := by
        intro m hm
        refine applyBits_low (cols k f σ) 5 (fun c hc => ?_) m hm
        simp only [cols,List.take_succ_cons,List.mem_cons] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | h
        all_goals first | exact cn_lt k _ | exact absurd h (by simp)
      have Lx (i : ℕ) (_ : i ≤ 5) (m : ℕ) (hm : m < 2^i) : L (2^i+m) = L (2^i) ^^^ L m := by
        change applyBits _ _ = _
        rw [show 2^i+m = m ^^^ 2^i from add_bit (Nat.testBit_lt_two_pow hm),applyBits_xor',Nat.xor_comm]
      have Lp (i : ℕ) (hi : i < 5) : L (2^i) = (cols k f σ).getD i 0 := by
        change applyBits (cols k f σ) (2^i) = _
        rw [applyBits_pow (cols k f σ) i hi,List.getD,List.getElem?_eq_getElem (show i < (cols k f σ).length from hi)]; rfl
      have Lj : L (2^j) = n := by rw [Lp j (by omega),List.getD,List.getElem?_eq_getElem hjl]; rfl
      have Li : ∀ i ≤ j, ∀ m < 2^i, L m = m := by
        intro i
        induction i with
        | zero => intro _ m hm; rw [show m = 0 by omega]; exact applyBits_zero' _
        | succ i ihi =>
          intro hi m hm
          rcases Nat.lt_or_ge m (2^i) with h | h
          · exact ihi (by omega) m h
          · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
            have hm' : m < 2^i := by rw [pow_succ] at hm; omega
            have e : (cols k f σ).getD i 0 = 2^i := by
              have h3 := congrArg (fun l => l.getD i 0) h2
              simpa [List.getD,show i < j by omega] using h3
            rw [Lx i (by omega) m hm',ihi (by omega) m hm',Lp i (by omega),e]
            exact ((add_bit (Nat.testBit_lt_two_pow hm')).trans (Nat.xor_comm _ _)).symm
      have p5 : 2^(j+1) ≤ 2^5 := Nat.pow_le_pow_right (by decide) (by omega)
      have pp := Nat.two_pow_pos j
      rw [pow_succ] at p5
      have hlev := hck j (by omega) n (by rw [← Lj]; exact hcl _ (by omega))
      simp only [levelV,Bool.or_eq_true] at hlev
      rcases hlev with ((h3 | h3) | h3) | h3
      · exfalso
        have : ((List.range (2^j)).all fun i => i == 0 || T0 i i) = true := by
          refine List.all_eq_true.mpr fun i hi => ?_
          have hi := List.mem_range.mp hi
          rcases Nat.eq_zero_or_pos i with rfl | h0
          · rfl
          · have h4 := hT i h0 (by omega)
            change T0 _ (L _) = true at h4
            rw [Li j le_rfl i hi] at h4
            rw [h4,Bool.or_true]
        rw [this] at h3; cases h3
      · exfalso
        have : ((List.range (2^j)).all fun i => T0 (2^j+i) (n ^^^ i)) = true := by
          refine List.all_eq_true.mpr fun i hi => ?_
          have hi := List.mem_range.mp hi
          have h4 := hT (2^j+i) (by omega) (by omega)
          change T0 _ (L _) = true at h4
          rwa [Lx j (by omega) i hi,Lj,Li j le_rfl i hi] at h4
        rw [this] at h3; cases h3
      · rw [beq_iff_eq] at h3
        refine runV_sound (fun cs => ∀ σ : MulAut Q, (∀ q, a.c (σ q) = a.c q) → cols k f σ = cs → Good pv m gs T σ) gens ?_ ((lv.getD j (0,[])).2.getD n []) _ ?_ σ h1 rfl
        · intro g g1 cs hP σ h1 h2
          obtain ⟨τ,t1,t2,t3,_⟩ := hG g g1
          exact back t1 (hP (τ*σ) (pre h1 t2) (by rw [colm,h2,t3]))
        · intro σ' h1' h2'
          refine ih (j+1) (by omega) σ' h1' ?_
          have e := List.take_append_drop (j+1) (cols k f σ)
          rw [h2',← e,runV_append,List.take_append_of_le_length (by rw [runV_length,List.length_take]; change j+1 ≤ min (j+1) 5; omega),
            List.take_of_length_le (by rw [runV_length,List.length_take]; exact min_le_left _ _),t1]
          exact h3
      · exfalso
        have e : (List.range (2^(j+1))).map L = List.range (2^j) ++ (List.range (2^j)).map (n ^^^ ·) := by
          rw [pow_succ,Nat.mul_two,List.range_add,List.map_append,List.map_map]
          congr 1
          · conv_rhs => rw [← List.map_id (List.range (2^j))]
            exact List.map_congr_left fun i hi => Li j le_rfl i (List.mem_range.mp hi)
          · exact List.map_congr_left fun i hi => by
              have hi := List.mem_range.mp hi
              exact (Lx j (by omega) i hi).trans (by rw [Lj,Li j le_rfl i hi])
        rw [← e] at h3
        have := goV_sound T0 _ L Lx (4-j) (j+1) (by omega) hT hcl h3
        cases this
  exact PV 5 0 rfl σ hσ rfl

end main
end Gruppen2048.Chain.Two
