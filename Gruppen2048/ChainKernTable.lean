module

public import Gruppen2048.ChainKernMove

/-! # Jede Gruppe Q hat eine Karte, jede Karte liefert die Präsentation zu ihrer Tabelle (d = 5, e = 3) -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC
open Gruppen2048.Flat.Mask (slot)
open Gruppen2048.Flat.S (X D Lin5 Bits valQ form transv Fix field mon Pos)

open scoped commutatorElement

/-- C auf dem i-ten Erzeuger. -/
def cbit (y : Typ) (i : ℕ) : Bool := i == 0 || (y == 1 && i == 1) || (y == 2 && i == 2)

def three (a b c : Bool) : ℕ := a.toNat + 2*b.toNat + 4*c.toNat

def tabS (y : Typ) (c i : ℕ) : ℕ := three (cbit y i && i == 0) (cbit y i && i == 1) (c.testBit (slot i i))

def tabP (y : Typ) (c i j : ℕ) : ℕ :=
  three ((cbit y i && j == 0) ^^ (cbit y j && i == 0)) ((cbit y i && j == 1) ^^ (cbit y j && i == 1)) (c.testBit (slot i j))

theorem three_lt (a b c : Bool) : three a b c < 2^3 := by revert a b c; decide

theorem three_bit (a b c : Bool) (m : ℕ) (hm : m < 3) :
    (three a b c).testBit m = if m = 0 then a else if m = 1 then b else c := by
  have : ∀ a b c : Bool, ∀ m : Fin 3, (three a b c).testBit m = if m.val = 0 then a else if m.val = 1 then b else c := by decide
  exact this a b c ⟨m,hm⟩

def ei (i : D) : X := fun j => if j = i then 1 else 0

theorem mon_one : ∀ i : D, ∀ k : Pos, mon (ei i) k = decide (k.val = slot i i) := by decide +kernel
theorem mon_two : ∀ i j : D, i < j → ∀ k : Pos, (mon (ei i + ei j) k ^^ (mon (ei i) k ^^ mon (ei j) k)) = decide (k.val = slot i j) := by
  decide +kernel
theorem slot_lt : ∀ i j : D, slot i j < 15 := by decide +kernel

theorem dot_one (a : Bits) (n : ℕ) (hn : n < 15) (s : Pos → Bool) (h : ∀ k, s k = decide (k.val = n)) :
    S.dot a s = field (a.val.testBit n) := by
  unfold S.dot
  rw [Fintype.sum_eq_single (⟨n,hn⟩ : Pos)]
  · rw [h,decide_eq_true rfl]; exact mul_one _
  · intro k hk
    rw [h,decide_eq_false (fun e => hk (Fin.ext e))]; exact mul_zero _

theorem dot_xor (a : Bits) (s t : Pos → Bool) : S.dot a (fun k => s k ^^ t k) = S.dot a s + S.dot a t := by
  unfold S.dot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [S.field_add]; ring

theorem val_one (a : Bits) (i : D) : valQ (form a) (ei i) = a.val.testBit (slot i i) := by
  rw [S.val_dot,dot_one a _ (slot_lt i i) _ (mon_one i),S.to_bool]

theorem val_two (a : Bits) (i j : D) (h : i < j) :
    (valQ (form a) (ei i + ei j) ^^ (valQ (form a) (ei i) ^^ valQ (form a) (ei j))) = a.val.testBit (slot i j) := by
  rw [S.val_dot,S.val_dot,S.val_dot,← S.bool_add,← S.bool_add,← dot_xor,← dot_xor,dot_one a _ (slot_lt i j) _ (mon_two i j h),S.to_bool]

namespace Std

variable {Q : Type} [Group Q] {A : Q → F} (s : Std Q A)

theorem br_left {g : Q → F} (hg : ∀ p ∈ series Q 1, ∀ q ∈ series Q 1, g (p*q) = g p + g q) (ht : g s.t = 0) (x y z : Q) :
    g ⁅x*y,z⁆ = g ⁅x,z⁆ + g ⁅y,z⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,hg _ (conj_mem' (c1 y z) x) _ (c1 x z),s.conj_other hg ht (c1 y z),add_comm]

theorem chart [Finite Q] (h1 : Nat.card (Q ⧸ series Q 1) = 2^5) (h2 : Nat.card (series Q 1) = 2^(3+1)) :
    ∃ (y : Typ) (c : Bits), Nonempty (Chart s y c) := by
  obtain ⟨k,hk⟩ := s.exists_coords h1 h2
  have ex (x : X) : ∃ q, ∀ i : D, k.X i q = x i := by
    obtain ⟨q,hq⟩ := k.X_sur fun i => if h : i < 5 then x ⟨i,h⟩ else 0
    exact ⟨q,fun i => by rw [hq i i.isLt,dite_eq_left i.isLt]⟩
  choose σ hσ using ex
  have hg := k.W_mul 2
  have ht := k.W_t 2 (by decide)
  have dep {p q : Q} (h : ∀ i : D, k.X i p = k.X i q) : k.W 2 (p^2) = k.W 2 (q^2) := k.sq_dep hg ht (fun i hi => h ⟨i,hi⟩)
  let φ : X → Vec 1 := fun x _ => k.W 2 (σ x^2)
  have hφ (q : Q) : φ (fun i => k.X i q) 0 = k.W 2 (q^2) := dep fun i => hσ _ i
  have hp (x y : X) : pol φ x y = fun _ => k.W 2 ⁅σ x,σ y⁆ := by
    funext i
    change k.W 2 (σ (x+y)^2) - k.W 2 (σ x^2) - k.W 2 (σ y^2) = _
    rw [dep (p := σ (x+y)) (q := σ x*σ y) (fun i => by rw [hσ,k.X_mul,hσ,hσ]; rfl),s.polar hg ht]; ring
  have hl {p q : Q} (h : ∀ i : D, k.X i p = k.X i q) (z : Q) : k.W 2 ⁅p,z⁆ = k.W 2 ⁅q,z⁆ := by
    have h1 := s.polar hg ht p z
    have h2 := s.polar hg ht q z
    rw [dep (p := p*z) (q := q*z) (fun i => by rw [k.X_mul,k.X_mul,h]),dep h,h2] at h1
    exact (add_left_cancel h1).symm
  have hr : diag (columns φ) = φ := by
    refine reconstruct φ ?_ fun x y z => ?_
    · funext i
      change k.W 2 (σ 0^2) = 0
      rw [dep (p := σ 0) (q := 1) (fun i => by rw [hσ]; exact (Std.hom_zero (k.X_mul i) (one_mem _)).symm),one_pow]
      exact Std.phi_zero hg
    · rw [hp,hp,hp]; funext i
      change k.W 2 _ = k.W 2 _ + k.W 2 _
      rw [hl (p := σ (x+y)) (q := σ x*σ y) (fun i => by rw [hσ,k.X_mul,hσ,hσ]; rfl),s.br_left hg ht]
  obtain ⟨c,hc⟩ := S.form_surj (columns φ)
  have hcc (q : Q) : S.bool (k.W 2 (q^2)) = valQ (form c) fun i => k.X i q := by
    rw [hc]
    change _ = S.bool (diag (columns φ) (fun i : D => k.X i q) 0)
    rw [hr]; exact congrArg _ (hφ q).symm
  rcases hk with h | h | ⟨_,h⟩
  · exact ⟨0,c,⟨{ k with hC := fun q => (h q).trans (k.X0 q).symm, hc := hcc }⟩⟩
  · refine ⟨1,c,⟨{ k with hC := fun q => ?_, hc := hcc }⟩⟩
    rw [h]; change _ = k.X 0 q + k.X 1 q; rw [k.X0,k.X1]
  · exact ⟨2,c,⟨{ k with hC := fun q => h q, hc := hcc }⟩⟩

end Std

theorem cform_ei : ∀ y : Typ, ∀ i : D, cform y (ei i) = if cbit y i then 1 else 0 := by decide +kernel

theorem pol_bits (u v : Bool) (n i j : ℕ) :
    ((if u then 1 else 0) * (if n = j then 1 else 0) + (if v then 1 else 0) * (if n = i then 1 else 0) : F) =
      if ((u && j == n) ^^ (v && i == n)) then 1 else 0 := by
  have h (m : ℕ) : (if n = m then 1 else 0 : F) = if (m == n) then 1 else 0 := by
    by_cases e : n = m
    · subst e; simp
    · rw [ite_eq_right e]; simp [Ne.symm e]
  rw [h i,h j]
  generalize (i == n) = a
  generalize (j == n) = b
  revert u v a b; decide

theorem Chart.frame {Q : Type} [Group Q] {A : Q → F} {s : Std Q A} {y : Typ} {c : Bits} (k : Chart s y c) :
    ∃ f : Frame s 5 3 (tabS y c) (tabP y c), f.X = k.X ∧ f.W = k.W := by
  have vec {i : ℕ} (hi : i < 5) {q : Q} (hq : ∀ j < 5, k.X j q = if j = i then 1 else 0) : (fun j : D => k.X j q) = ei ⟨i,hi⟩ := by
    funext j
    rw [hq j j.isLt]; unfold ei
    by_cases h : j.val = i
    · rw [ite_eq_left h,ite_eq_left (Fin.ext h)]
    · rw [ite_eq_right h,ite_eq_right fun e => h (congrArg Fin.val e)]
  have Cq {i : ℕ} (hi : i < 5) {q : Q} (hq : ∀ j < 5, k.X j q = if j = i then 1 else 0) : s.C q = if cbit y i then 1 else 0 := by
    rw [k.hC,vec hi hq,cform_ei]
  have Aq {i : ℕ} {q : Q} (hq : ∀ j < 5, k.X j q = if j = i then 1 else 0) : A q = if 0 = i then 1 else 0 := by
    rw [← k.X0]; exact hq 0 (by decide)
  have Bq {i : ℕ} {q : Q} (hq : ∀ j < 5, k.X j q = if j = i then 1 else 0) : s.B q = if 1 = i then 1 else 0 := by
    rw [← k.X1]; exact hq 1 (by decide)
  have fb (z : F) (b : Bool) (h : S.bool z = b) : z = if b then 1 else 0 := by rw [← h]; exact (S.to_field z).symm
  have cases3 {m : ℕ} (hm : m < 3) : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  refine k.toCoords.frame _ _ (fun i hi => ⟨three_lt _ _ _,fun q hq m hm => ?_⟩) fun i hi j hj hij => ⟨three_lt _ _ _,fun p q hp hq m hm => ?_⟩
  · rw [tabS,three_bit _ _ _ m hm]
    rcases cases3 hm with rfl | rfl | rfl
    · rw [k.W0 _ (p1 q),s.a_sq,Cq hi hq,Aq hq]
      by_cases h : i = 0
      · subst h; cases cbit y 0 <;> simp
      · rw [ite_eq_right (Ne.symm h)]; simp [h]
    · rw [k.W1 _ (p1 q),s.b_sq,Cq hi hq,Bq hq]
      by_cases h : i = 1
      · subst h; cases cbit y 1 <;> simp
      · rw [ite_eq_right (Ne.symm h)]; simp [h]
    · refine fb _ _ ?_
      rw [k.hc,vec hi hq,val_one]; rfl
  · rw [tabP,three_bit _ _ _ m hm]
    rcases cases3 hm with rfl | rfl | rfl
    · have h1 := s.polar s.a_mul s.a_t p q
      rw [s.a_sq,s.a_sq,s.a_sq,s.C_mul,s.A_mul,Cq hi hp,Cq hj hq,Aq hp,Aq hq] at h1
      have h2 : s.a ⁅p,q⁆ = (if cbit y i then 1 else 0) * (if 0 = j then 1 else 0) + (if cbit y j then 1 else 0) * (if 0 = i then 1 else 0) := by
        linear_combination -h1
      rw [k.W0 _ (c1 p q),h2]
      exact pol_bits _ _ _ _ _
    · have h1 := s.polar s.b_mul s.b_t p q
      rw [s.b_sq,s.b_sq,s.b_sq,s.C_mul,s.B_mul,Cq hi hp,Cq hj hq,Bq hp,Bq hq] at h1
      have h2 : s.b ⁅p,q⁆ = (if cbit y i then 1 else 0) * (if 1 = j then 1 else 0) + (if cbit y j then 1 else 0) * (if 1 = i then 1 else 0) := by
        linear_combination -h1
      rw [k.W1 _ (c1 p q),h2]
      exact pol_bits _ _ _ _ _
    · refine fb _ _ ?_
      have h1 := s.polar (k.W_mul 2) (k.W_t 2 (by decide)) p q
      have h2 := congrArg S.bool h1
      rw [S.bool_add,S.bool_add,k.hc,k.hc,k.hc,vec hi hp,vec hj hq] at h2
      have h3 : (fun l : D => k.X l (p*q)) = ei ⟨i,hi⟩ + ei ⟨j,hj⟩ := by
        rw [← vec hi hp,← vec hj hq]; funext l; exact k.X_mul l p q
      rw [h3] at h2
      have h4 := val_two c ⟨i,hi⟩ ⟨j,hj⟩ hij
      rw [h2] at h4
      change _ = c.val.testBit (slot i j)
      rw [← h4]
      cases S.bool (k.W 2 ⁅p,q⁆) <;> cases valQ (form c) (ei ⟨i,hi⟩) <;> cases valQ (form c) (ei ⟨j,hj⟩) <;> rfl

end Gruppen2048.Chain.Two
