module

public import Gruppen2048.ChainKernStd
public import Gruppen2048.PcFamily

/-! # Angepasste Erzeuger und die Präsentation von Q

Q hat Erzeuger x₀,…,x_{d-1}, w₀,…,w_{e-1}, t. Alle Relationen liest man an den Quadraten und Kommutatoren der xᵢ ab,
und diese sind durch zwei Tabellen `S`, `P` von Bitzahlen gegeben. -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC

open scoped commutatorElement

/-- Elementarabelscher Rest. -/
def rowsPhi : ℕ → PC.Code
  | 0 => []
  | m+1 => ⟨0,(List.range m).map (2^·)⟩ :: rowsPhi m

/-- Zeile von xᵢ, wenn danach noch n weitere x folgen. -/
def rowX (e : ℕ) (S : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (i n : ℕ) : Row :=
  ⟨S i <<< n,(List.range n).map (fun j => P i (i+1+j) <<< n + 2^j) ++
    ((List.range e).map (fun m => (2^m + if (m = 0 ∧ i = 1) ∨ (m = 1 ∧ i = 0) then 2^e else 0) <<< n) ++ [2^e <<< n])⟩

def rowsX (e : ℕ) (S : ℕ → ℕ) (P : ℕ → ℕ → ℕ) : ℕ → ℕ → PC.Code
  | _, 0 => rowsPhi (e+1)
  | i, n+1 => rowX e S P i n :: rowsX e S P (i+1) n

theorem rowsPhi_length (m) : (rowsPhi m).length = m := by induction m <;> simp_all [rowsPhi]

theorem rowsX_length (e S P i n) : (rowsX e S P i n).length = n + (e+1) := by
  induction n generalizing i with
  | zero => simp [rowsX,rowsPhi_length]
  | succ n ih => simp [rowsX,ih]; omega

theorem exists_bits (n : ℕ) (b : ℕ → Bool) : ∃ m < 2^n, ∀ l < n, m.testBit l = b l := by
  induction n generalizing b with
  | zero => exact ⟨0,by decide,by omega⟩
  | succ n ih =>
    obtain ⟨m,h1,h2⟩ := ih fun l => b (l+1)
    refine ⟨Nat.bit (b 0) m,?_,fun l hl => ?_⟩
    · rw [Nat.bit_val,pow_succ]; cases b 0 <;> simp <;> omega
    · cases l with
      | zero => exact Nat.testBit_bit_zero _ _
      | succ l => rw [Nat.testBit_bit_succ]; exact h2 l (by omega)

section words

variable {G : Type} [Group G]

theorem word_zero' (l : List G) : word l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [word,ih]

theorem word_even (x : G) (l : List G) (n : ℕ) : word (x::l) (n <<< 1) = word l n := by
  have h0 : (n <<< 1).testBit 0 = false := by simp [Nat.shiftLeft_eq]
  rw [word,h0,ite_eq_right (by decide),Nat.shiftLeft_shiftRight]

theorem word_odd (x : G) (l : List G) (n : ℕ) : word (x::l) (n <<< 1 + 1) = word l n * x := by
  have h0 : (n <<< 1 + 1).testBit 0 = true := by simp [Nat.shiftLeft_eq]
  have h1 : (n <<< 1 + 1) >>> 1 = n := by rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; omega
  rw [word,h0,ite_eq_left rfl,h1]

theorem word_shift (l l' : List G) (n : ℕ) : word (l++l') (n <<< l.length) = word l' n := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.length_cons,Nat.shiftLeft_add,List.cons_append,word_even,ih]

theorem word_shift_add (l l' : List G) (n j k : ℕ) (hk : l.length = k) (hj : j < l.length) :
    word (l++l') (n <<< k + 2^j) = word l' n * l[j] := by
  subst hk
  induction l generalizing j with
  | nil => simp at hj
  | cons x l ih =>
    rw [List.length_cons,Nat.shiftLeft_add,List.cons_append]
    cases j with
    | zero => rw [pow_zero,word_odd,word_shift]; rfl
    | succ j =>
      have : n <<< l.length <<< 1 + 2^(j+1) = (n <<< l.length + 2^j) <<< 1 := by
        simp only [Nat.shiftLeft_eq,pow_succ]; ring
      rw [this,word_even,ih j (by simpa using hj)]; rfl

end words

/-- Angepasste Erzeuger samt Dualkoordinaten. -/
structure Frame {Q : Type} [Group Q] {A : Q → F} (s : Std Q A) (d e : ℕ) (S : ℕ → ℕ) (P : ℕ → ℕ → ℕ) where
  x : ℕ → Q
  w : ℕ → Q
  X : ℕ → Q → F
  W : ℕ → Q → F
  X_mul : ∀ i p q, X i (p*q) = X i p + X i q
  X_x : ∀ i < d, ∀ j < d, X i (x j) = if i = j then 1 else 0
  X_span : ∀ q, (∀ i < d, X i q = 0) → q ∈ series Q 1
  w_mem : ∀ m < e, w m ∈ series Q 1
  W_mul : ∀ m, ∀ p ∈ series Q 1, ∀ q ∈ series Q 1, W m (p*q) = W m p + W m q
  W_w : ∀ m < e, ∀ l < e, W m (w l) = if m = l then 1 else 0
  W_t : ∀ m < e, W m s.t = 0
  k_w : ∀ m < e, s.k (w m) = 0
  W_span : ∀ q ∈ series Q 1, (∀ m < e, W m q = 0) → s.k q = 0 → q = 1
  two : 2 ≤ d
  two' : 2 ≤ e
  X0 : ∀ q, X 0 q = A q
  X1 : ∀ q, X 1 q = s.B q
  W0 : ∀ q ∈ series Q 1, W 0 q = s.a q
  W1 : ∀ q ∈ series Q 1, W 1 q = s.b q
  S_eq : ∀ i < d, ∀ m < e, W m (x i^2) = if (S i).testBit m then 1 else 0
  P_eq : ∀ i < d, ∀ j < d, i < j → ∀ m < e, W m ⁅x i,x j⁆ = if (P i j).testBit m then 1 else 0
  S_lt : ∀ i < d, S i < 2^e
  P_lt : ∀ i < d, ∀ j < d, i < j → P i j < 2^e
  S_k : ∀ i < d, s.k (x i^2) = 0
  P_k : ∀ i < d, ∀ j < d, i < j → s.k ⁅x i,x j⁆ = 0

namespace Frame

variable {Q : Type} [Group Q] {A : Q → F} {s : Std Q A} {d e : ℕ} {S : ℕ → ℕ} {P : ℕ → ℕ → ℕ} (f : Frame s d e S P)

def tailList : List Q := (List.range e).map f.w ++ [s.t]

def list (i n : ℕ) : List Q := (List.range' i n).map f.x ++ f.tailList

theorem t_phi : s.t ∈ series Q 1 := series_antitone (by decide) s.t_mem

theorem list_succ (i n) : f.list i (n+1) = f.x i :: f.list (i+1) n := by simp [list,List.range'_succ]

theorem t_sq : s.t^2 = 1 := s.sq_one _ t_phi

/-- Lesen eines Worts in w₀,…,t. -/
theorem read_list (l : List Q) (hl : ∀ q ∈ l, q ∈ series Q 1) (n : ℕ) (g : Q → F)
    (hg : ∀ p ∈ series Q 1, ∀ q ∈ series Q 1, g (p*q) = g p + g q) :
    word l n ∈ series Q 1 ∧ g (word l n) = ∑ i : Fin l.length, if n.testBit i then g l[i] else 0 := by
  have g1 : g 1 = 0 := by
    have := hg 1 (one_mem _) 1 (one_mem _); rwa [one_mul,left_eq_add] at this
  induction l generalizing n with
  | nil => exact ⟨one_mem _,by simpa [word] using g1⟩
  | cons x l ih =>
    obtain ⟨h1,h2⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (n >>> 1)
    have hx := hl x List.mem_cons_self
    have hsum : (∑ i : Fin (x::l).length, if n.testBit i then g (x::l)[i] else 0) =
        (if n.testBit 0 then g x else 0) + g (word l (n >>> 1)) := by
      rw [h2]
      have := Fin.sum_univ_succ (n := l.length) (fun i : Fin (l.length+1) => if n.testBit i.val then g ((x::l)[i.val]'(by simpa using i.isLt)) else 0)
      refine this.trans ?_
      simp [Nat.testBit_shiftRight,Nat.add_comm]
    have hw : word (x::l) n = if n.testBit 0 then word l (n >>> 1) * x else word l (n >>> 1) := rfl
    rw [hsum,hw]
    split
    · rename_i h; exact ⟨mul_mem h1 hx,by rw [hg _ h1 _ hx,add_comm]⟩
    · exact ⟨h1,by rw [zero_add]⟩

theorem tail_mem : ∀ q ∈ f.tailList, q ∈ series Q 1 := by
  intro q hq
  simp only [tailList,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton] at hq
  rcases hq with ⟨m,hm,rfl⟩ | rfl
  · exact f.w_mem m hm
  · exact t_phi

theorem tail_length : f.tailList.length = e+1 := by simp [tailList]

theorem ext_phi {p q : Q} (hp : p ∈ series Q 1) (hq : q ∈ series Q 1) (h : ∀ m < e, f.W m p = f.W m q)
    (hk : s.k p = s.k q) : p = q := by
  have hi : q^2 = 1 := s.sq_one q hq
  have h1 : p*q = 1 := f.W_span _ (mul_mem hp hq) (fun m hm => by
    rw [f.W_mul m _ hp _ hq,h m hm]; exact CharTwo.add_self_eq_zero _) (by
    rw [s.k_mul _ hp _ hq,hk]; exact CharTwo.add_self_eq_zero _)
  rw [sq] at hi
  exact mul_right_cancel (h1.trans hi.symm)

theorem tail_W (m : ℕ) (hm : m < e) (n : ℕ) : f.W m (word f.tailList n) = if n.testBit m then 1 else 0 := by
  rw [(read_list _ f.tail_mem n _ (f.W_mul m)).2]
  have hm' : m < f.tailList.length := by rw [tail_length]; omega
  rw [Finset.sum_eq_single (⟨m,hm'⟩ : Fin _)]
  · have : f.tailList[m] = f.w m := by
      simp only [tailList]; rw [List.getElem_append_left (by simpa using hm)]; simp
    simp only [Fin.getElem_fin,this,f.W_w m hm m hm,ite_true]
  · intro i _ hi
    have hi' : i.val < e+1 := i.isLt.trans_eq f.tail_length
    have : f.W m f.tailList[i.val] = 0 := by
      rcases Nat.lt_or_ge i.val e with h | h
      · have : f.tailList[i.val] = f.w i.val := by
          simp only [tailList]; rw [List.getElem_append_left (by simpa using h)]; simp
        rw [this,f.W_w m hm _ h,ite_eq_right]
        intro e'; exact hi (Fin.ext e'.symm)
      · have : f.tailList[i.val] = s.t := by
          have hh : i.val = e := by omega
          simp only [tailList]; rw [List.getElem_append_right (by simp; omega)]; simp
        rw [this,f.W_t m hm]
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem tail_k (n : ℕ) : s.k (word f.tailList n) = if n.testBit e then 1 else 0 := by
  rw [(read_list _ f.tail_mem n _ s.k_mul).2]
  have hm' : e < f.tailList.length := by rw [tail_length]; omega
  rw [Finset.sum_eq_single (⟨e,hm'⟩ : Fin _)]
  · have : f.tailList[e] = s.t := by
      simp only [tailList]; rw [List.getElem_append_right (by simp)]; simp
    simp only [Fin.getElem_fin,this,s.k_t]
  · intro i _ hi
    have hi' : i.val < e+1 := i.isLt.trans_eq f.tail_length
    have h : i.val < e := lt_of_le_of_ne (by omega) fun h => hi (Fin.ext h)
    have : f.tailList[i.val] = f.w i.val := by
      simp only [tailList]; rw [List.getElem_append_left (by simpa using h)]; simp
    simp [this,f.k_w _ h]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem tail_word (n : ℕ) : word f.tailList n ∈ series Q 1 := (read_list _ f.tail_mem n _ s.k_mul).1

/-- Erkennen eines Elements von Φ(Q). -/
theorem eq_word {q : Q} (hq : q ∈ series Q 1) (n : ℕ) (hn : ∀ m < e, f.W m q = if n.testBit m then 1 else 0)
    (hk : s.k q = if n.testBit e then 1 else 0) : q = word f.tailList n :=
  f.ext_phi hq (f.tail_word n) (fun m hm => by rw [hn m hm,f.tail_W m hm]) (by rw [hk,tail_k])

theorem phi_relations (s : Std Q A) (l : List Q) (hl : ∀ q ∈ l, q ∈ series Q 1) : Relations (rowsPhi l.length) l := by
  induction l with
  | nil => exact trivial
  | cons x l ih =>
    have h := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    refine ⟨h,?_,?_⟩
    · rw [word_zero']; exact s.sq_one x (hl x List.mem_cons_self)
    · rw [List.map_map]
      have h1 := Relations.map_word_two_pow h
      rw [rowsPhi_length] at h1
      refine Eq.trans ?_ h1.symm
      conv_rhs => rw [← List.map_id l]
      refine List.map_congr_left fun y hy => ?_
      rw [s.comm x (hl x List.mem_cons_self) y (hl y (List.mem_cons_of_mem _ hy)),mul_inv_cancel_right]; rfl

theorem bit_pow (m n : ℕ) : (2^m).testBit n = decide (m = n) := Nat.testBit_two_pow

theorem conj_phi {q : Q} (hq : q ∈ series Q 1) (x : Q) : x*q*x⁻¹ ∈ series Q 1 := (inferInstance : (series Q 1).Normal).conj_mem _ hq x

theorem conj_w (i m : ℕ) (hi : i < d) (hm : m < e) :
    f.x i * f.w m * (f.x i)⁻¹ = word f.tailList (2^m + if (m = 0 ∧ i = 1) ∨ (m = 1 ∧ i = 0) then 2^e else 0) := by
  have d0 := f.two; have e0 := f.two'
  have hw := f.w_mem m hm
  have h1 : f.x i * f.w m * (f.x i)⁻¹ = ⁅f.w m,f.x i⁆⁻¹ * f.w m := by rw [commutatorElement_def]; group
  have h2 := s.act _ hw (f.x i)
  rw [← f.W0 _ hw,← f.W1 _ hw,← f.X0,← f.X1,f.W_w 0 (by omega) m hm,f.W_w 1 (by omega) m hm,f.X_x 0 (by omega) i hi,
    f.X_x 1 (by omega) i hi] at h2
  have ti : s.t⁻¹ = s.t := inv_eq_of_mul_eq_one_left (by rw [← sq]; exact t_sq)
  have key : (((if 0 = m then (1:F) else 0) * (if 1 = i then 1 else 0) + (if 1 = m then 1 else 0) * (if 0 = i then 1 else 0)) = 0) ↔
      ¬((m = 0 ∧ i = 1) ∨ (m = 1 ∧ i = 0)) := by
    clear h1 h2 hw; rcases m with _|_|m <;> rcases i with _|_|i <;> simp
  refine f.eq_word (conj_phi hw _) _ (fun l hl => ?_) ?_
  · rw [h1]
    have t0 : f.W l ⁅f.w m,f.x i⁆⁻¹ = 0 := by
      by_cases hh : (m = 0 ∧ i = 1) ∨ (m = 1 ∧ i = 0)
      · rw [h2,ite_eq_right (fun h => key.mp h hh),ti,f.W_t l hl]
      · rw [h2,ite_eq_left (key.mpr hh),inv_one]
        have := f.W_mul l 1 (one_mem _) 1 (one_mem _); rwa [one_mul,left_eq_add] at this
    rw [f.W_mul l _ (inv_mem (series_antitone (by decide : 1 ≤ 2) (br_mem hw _))) _ hw,t0,zero_add,f.W_w l hl m hm]
    congr 1
    split
    · rw [Nat.add_comm,Nat.testBit_two_pow_add_gt hl,bit_pow]; simp [eq_comm]
    · rw [Nat.add_zero,bit_pow]; simp [eq_comm]
  · rw [h1,s.k_mul _ (inv_mem (series_antitone (by decide : 1 ≤ 2) (br_mem hw _))) _ hw,f.k_w m hm,add_zero,h2]
    by_cases hh : (m = 0 ∧ i = 1) ∨ (m = 1 ∧ i = 0)
    · rw [ite_eq_right (fun h => key.mp h hh),ti,s.k_t,ite_eq_left hh,Nat.add_comm,Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow (Nat.pow_lt_pow_right (by decide) hm)]; rfl
    · rw [ite_eq_left (key.mpr hh),inv_one,ite_eq_right hh,Nat.add_zero,Nat.testBit_lt_two_pow (Nat.pow_lt_pow_right (by decide) hm)]
      have := s.k_mul 1 (one_mem _) 1 (one_mem _); rwa [one_mul,left_eq_add] at this

theorem relations (i n : ℕ) (h : i + n = d) : Relations (rowsX e S P i n) (f.list i n) := by
  induction n generalizing i with
  | zero =>
    have := phi_relations s f.tailList f.tail_mem
    rw [tail_length] at this
    simpa [list,rowsX] using this
  | succ n ih =>
    have hi : i < d := by omega
    have hl : ((List.range' (i+1) n).map f.x).length = n := by simp
    rw [list_succ]
    refine ⟨ih (i+1) (by omega),?_,?_⟩
    · have := word_shift ((List.range' (i+1) n).map f.x) f.tailList (S i)
      rw [hl] at this
      refine Eq.trans ?_ this.symm
      refine f.eq_word (pow_mem_series _ 1) _ (f.S_eq i hi) ?_
      rw [pow_one,f.S_k i hi,Nat.testBit_lt_two_pow (f.S_lt i hi)]; rfl
    · simp only [rowX,list,tailList,List.map_append,List.map_map]
      congr 1
      · refine List.ext_getElem (by simp) fun j h1 h2 => ?_
        have hj : j < n := by simpa using h1
        simp only [List.getElem_map,List.getElem_range',List.getElem_range,Function.comp_apply]
        have := word_shift_add ((List.range' (i+1) n).map f.x) f.tailList (P i (i+1+j)) j n hl (by simpa using hj)
        refine Eq.trans ?_ this.symm
        simp only [List.getElem_map,List.getElem_range',Nat.one_mul]
        have hc : ⁅f.x i,f.x (i+1+j)⁆ = word f.tailList (P i (i+1+j)) :=
          f.eq_word (by rw [series_succ]; exact Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))) _
            (f.P_eq i hi _ (by omega) (by omega)) (by
              rw [f.P_k i hi _ (by omega) (by omega),Nat.testBit_lt_two_pow (f.P_lt i hi _ (by omega) (by omega))]; rfl)
        rw [← hc,commutatorElement_def]; group
      · congr 1
        · refine List.map_congr_left fun m hm => ?_
          have := word_shift ((List.range' (i+1) n).map f.x) f.tailList (2^m + if (m = 0 ∧ i = 1) ∨ (m = 1 ∧ i = 0) then 2^e else 0)
          rw [hl] at this
          exact (f.conj_w i m hi (List.mem_range.mp hm)).trans this.symm
        · simp only [List.map_cons,List.map_nil]
          have := word_shift ((List.range' (i+1) n).map f.x) f.tailList (2^e)
          rw [hl] at this
          rw [s.t_comm,mul_inv_cancel_right]
          refine congrArg (fun q => [q]) (Eq.trans ?_ this.symm)
          refine f.eq_word t_phi _ (fun m hm => ?_) ?_
          · rw [f.W_t m hm,bit_pow]; simp; omega
          · rw [s.k_t,bit_pow]; simp

theorem reach (n i : ℕ) (h : i + n = d) (q : Q) (hq : ∀ j < i, f.X j q = 0) :
    ∃ m < 2^(n+(e+1)), q = word (f.list i n) m := by
  induction n generalizing i q with
  | zero =>
    have hq' := f.X_span q fun j hj => hq j (by omega)
    obtain ⟨m,h1,h2⟩ := exists_bits (e+1) fun l => decide ((if l < e then f.W l q else s.k q) = 1)
    refine ⟨m,by simpa using h1,?_⟩
    have b2 (z : F) : z = if decide (z = 1) then 1 else 0 := by
      rcases scalar_cases z with rfl | rfl <;> decide
    simp only [list,List.range'_zero,List.map_nil,List.nil_append]
    refine f.eq_word hq' m (fun l hl => ?_) ?_
    · rw [h2 l (by omega),ite_eq_left hl]; exact b2 _
    · rw [h2 e (by omega),ite_eq_right (c := e < e) (lt_irrefl e)]; exact b2 _
  | succ n ih =>
    have hi : i < d := by omega
    have xi (q : Q) (j : ℕ) : f.X j q⁻¹ = f.X j q := by
      have h0 : f.X j 1 = 0 := by have := f.X_mul j 1 1; rwa [one_mul,left_eq_add] at this
      have := f.X_mul j q q⁻¹
      rw [mul_inv_cancel,h0] at this
      exact (CharTwo.add_eq_zero.mp this.symm).symm
    rw [list_succ]
    rcases scalar_cases (f.X i q) with h0 | h0
    · obtain ⟨m,h1,h2⟩ := ih (i+1) (by omega) q fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact hq j h
        · exact h0
      refine ⟨m <<< 1,?_,by rw [word_even]; exact h2⟩
      rw [Nat.shiftLeft_eq,show n+1+(e+1) = (n+(e+1))+1 by omega,pow_succ]; omega
    · obtain ⟨m,h1,h2⟩ := ih (i+1) (by omega) (q*(f.x i)⁻¹) fun j hj => by
        rw [f.X_mul,xi,f.X_x j (by omega) i hi]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · rw [hq j h,ite_eq_right (by omega),add_zero]
        · rw [h0,ite_eq_left rfl]; exact CharTwo.add_self_eq_zero _
      refine ⟨m <<< 1 + 1,?_,by rw [word_odd,← h2,inv_mul_cancel_right]⟩
      rw [Nat.shiftLeft_eq,show n+1+(e+1) = (n+(e+1))+1 by omega,pow_succ]; omega

theorem presents (hc : Nat.card Q = 2^(d+(e+1))) : Presents (rowsX e S P 0 d) (f.list 0 d) := by
  refine ⟨f.relations 0 d (by omega),?_⟩
  have sur : Function.Surjective fun n : Fin (2^(rowsX e S P 0 d).length) => word (f.list 0 d) n.val := by
    intro q
    obtain ⟨m,h1,h2⟩ := f.reach d 0 (by omega) q (by simp)
    exact ⟨⟨m,by rwa [rowsX_length]⟩,h2.symm⟩
  exact sur.bijective_of_nat_card_le (by rw [hc,Nat.card_fin,rowsX_length])

end Frame
end Gruppen2048.Chain.Two
