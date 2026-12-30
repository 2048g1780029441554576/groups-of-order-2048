module

public import Gruppen2048.ChainDuoMove
public import Gruppen2048.ChainKernTable

/-! # Jede Gruppe Q hat eine Karte, jede Karte liefert die Präsentation zu ihrer Tabelle (d = 4, e = 4) -/

@[expose] public section

namespace Gruppen2048.Chain.Two.Duo

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC
open Gruppen2048.Flat.Mask (slot)
open Gruppen2048.Flat.L (X D Lin4 valQ form transv Fix bool field mon Pos)

open scoped commutatorElement

def four (a b c d : Bool) : ℕ := a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

def tabS (y : Typ) (c i : ℕ) : ℕ := four (cbit y i && i == 0) (cbit y i && i == 1) (c.testBit (slot i i)) (c.testBit (slot i i + 10))

def tabP (y : Typ) (c i j : ℕ) : ℕ :=
  four ((cbit y i && j == 0) ^^ (cbit y j && i == 0)) ((cbit y i && j == 1) ^^ (cbit y j && i == 1)) (c.testBit (slot i j)) (c.testBit (slot i j + 10))

theorem four_lt (a b c d : Bool) : four a b c d < 2^4 := by revert a b c d; decide

theorem four_bit (a b c d : Bool) (m : ℕ) (hm : m < 4) :
    (four a b c d).testBit m = if m = 0 then a else if m = 1 then b else if m = 2 then c else d := by
  have : ∀ a b c d : Bool, ∀ m : Fin 4, (four a b c d).testBit m = if m.val = 0 then a else if m.val = 1 then b else if m.val = 2 then c else d := by decide
  exact this a b c d ⟨m,hm⟩

def ei (i : D) : X := fun j => if j = i then 1 else 0

theorem mon_one : ∀ i : D, ∀ k : Pos, mon (ei i) k = decide (k.val = slot i i) := by decide +kernel
theorem mon_two : ∀ i j : D, i < j → ∀ k : Pos, (mon (ei i + ei j) k ^^ (mon (ei i) k ^^ mon (ei j) k)) = decide (k.val = slot i j) := by
  decide +kernel
theorem slot_lt : ∀ i j : D, slot i j < 10 := by decide +kernel

theorem dot_one (a : L.Bits) (n : ℕ) (hn : n < 10) (s : Pos → Bool) (h : ∀ k, s k = decide (k.val = n)) :
    L.dot a s = field (a.val.testBit n) := by
  unfold L.dot
  rw [Fintype.sum_eq_single (⟨n,hn⟩ : Pos)]
  · rw [h,decide_eq_true rfl]; exact mul_one _
  · intro k hk
    rw [h,decide_eq_false (fun e => hk (Fin.ext e))]; exact mul_zero _

theorem dot_xor (a : L.Bits) (s t : Pos → Bool) : L.dot a (fun k => s k ^^ t k) = L.dot a s + L.dot a t := by
  unfold L.dot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [L.field_add]; ring

theorem val_one (a : L.Bits) (i : D) : valQ (form a) (ei i) = a.val.testBit (slot i i) := by
  rw [L.val_dot,dot_one a _ (slot_lt i i) _ (mon_one i),L.to_bool]

theorem val_two (a : L.Bits) (i j : D) (h : i < j) :
    (valQ (form a) (ei i + ei j) ^^ (valQ (form a) (ei i) ^^ valQ (form a) (ei j))) = a.val.testBit (slot i j) := by
  rw [L.val_dot,L.val_dot,L.val_dot,← L.bool_add,← L.bool_add,← dot_xor,← dot_xor,dot_one a _ (slot_lt i j) _ (mon_two i j h),L.to_bool]

section chart

variable {Q : Type} [Group Q] {A : Q → F} {s : Std Q A}

/-- Eine Koordinate auf Φ, die t nicht sieht, gibt eine quadratische Form auf Q/Φ. -/
theorem read_form (k : Coords s 4 4) (m : ℕ) (hm : m < 4) : ∃ c : L.Bits, ∀ q, bool (k.W m (q^2)) = valQ (form c) fun i => k.X i q := by
  have ex (x : X) : ∃ q, ∀ i : D, k.X i q = x i := by
    obtain ⟨q,hq⟩ := k.X_sur fun i => if h : i < 4 then x ⟨i,h⟩ else 0
    exact ⟨q,fun i => by rw [hq i i.isLt,dite_eq_left i.isLt]⟩
  choose σ hσ using ex
  have hg := k.W_mul m
  have ht := k.W_t m hm
  have dep {p q : Q} (h : ∀ i : D, k.X i p = k.X i q) : k.W m (p^2) = k.W m (q^2) := k.sq_dep hg ht (fun i hi => h ⟨i,hi⟩)
  let φ : X → Vec 1 := fun x _ => k.W m (σ x^2)
  have hφ (q : Q) : φ (fun i => k.X i q) 0 = k.W m (q^2) := dep fun i => hσ _ i
  have hp (x y : X) : pol φ x y = fun _ => k.W m ⁅σ x,σ y⁆ := by
    funext i
    change k.W m (σ (x+y)^2) - k.W m (σ x^2) - k.W m (σ y^2) = _
    rw [dep (p := σ (x+y)) (q := σ x*σ y) (fun i => by rw [hσ,k.X_mul,hσ,hσ]; rfl),s.polar hg ht]; ring
  have hl {p q : Q} (h : ∀ i : D, k.X i p = k.X i q) (z : Q) : k.W m ⁅p,z⁆ = k.W m ⁅q,z⁆ := by
    have h1 := s.polar hg ht p z
    have h2 := s.polar hg ht q z
    rw [dep (p := p*z) (q := q*z) (fun i => by rw [k.X_mul,k.X_mul,h]),dep h,h2] at h1
    exact (add_left_cancel h1).symm
  have hr : diag (columns φ) = φ := by
    refine reconstruct φ ?_ fun x y z => ?_
    · funext i
      change k.W m (σ 0^2) = 0
      rw [dep (p := σ 0) (q := 1) (fun i => by rw [hσ]; exact (Std.hom_zero (k.X_mul i) (one_mem _)).symm),one_pow]
      exact Std.phi_zero hg
    · rw [hp,hp,hp]; funext i
      change k.W m _ = k.W m _ + k.W m _
      rw [hl (p := σ (x+y)) (q := σ x*σ y) (fun i => by rw [hσ,k.X_mul,hσ,hσ]; rfl),s.br_left hg ht]
  obtain ⟨c,hc⟩ := L.form_surj (columns φ)
  refine ⟨c,fun q => ?_⟩
  rw [hc]
  change _ = bool (diag (columns φ) (fun i : D => k.X i q) 0)
  rw [hr]; exact congrArg _ (hφ q).symm

/-- Zwei Hälften zusammensetzen. -/
theorem join (a b : L.Bits) : ∃ c : Bits, lo c = a ∧ hi c = b :=
  ⟨⟨a.val+2^10*b.val,by have := a.isLt; have := b.isLt; omega⟩,Fin.ext (by have := a.isLt; change (a.val+2^10*b.val)%2^10 = a.val; omega),
    Fin.ext (by have := a.isLt; change (a.val+2^10*b.val)/2^10 = b.val; omega)⟩

theorem chart [Finite Q] (s : Std Q A) (h1 : Nat.card (Q ⧸ series Q 1) = 2^4) (h2 : Nat.card (series Q 1) = 2^(4+1)) :
    ∃ (y : Typ) (c : Bits), Nonempty (Chart s y c) := by
  obtain ⟨k,hk⟩ := s.exists_coords h1 h2
  obtain ⟨c1,e1⟩ := read_form k 2 (by decide)
  obtain ⟨c2,e2⟩ := read_form k 3 (by decide)
  obtain ⟨c,rfl,rfl⟩ := join c1 c2
  rcases hk with h | h | ⟨_,h⟩
  · exact ⟨0,c,⟨{ k with hC := fun q => (h q).trans (k.X0 q).symm, h2 := e1, h3 := e2 }⟩⟩
  · refine ⟨1,c,⟨{ k with hC := fun q => ?_, h2 := e1, h3 := e2 }⟩⟩
    rw [h]; change _ = k.X 0 q + k.X 1 q; rw [k.X0,k.X1]
  · exact ⟨2,c,⟨{ k with hC := fun q => h q, h2 := e1, h3 := e2 }⟩⟩

end chart

theorem cform_ei : ∀ y : Typ, ∀ i : D, cform y (ei i) = if cbit y i then 1 else 0 := by decide +kernel

theorem Chart.frame {Q : Type} [Group Q] {A : Q → F} {s : Std Q A} {y : Typ} {c : Bits} (k : Chart s y c) :
    ∃ f : Frame s 4 4 (tabS y c) (tabP y c), f.X = k.X ∧ f.W = k.W := by
  have vec {i : ℕ} (hi : i < 4) {q : Q} (hq : ∀ j < 4, k.X j q = if j = i then 1 else 0) : (fun j : D => k.X j q) = ei ⟨i,hi⟩ := by
    funext j
    rw [hq j j.isLt]; unfold ei
    by_cases h : j.val = i
    · rw [ite_eq_left h,ite_eq_left (Fin.ext h)]
    · rw [ite_eq_right h,ite_eq_right fun e => h (congrArg Fin.val e)]
  have Cq {i : ℕ} (hi : i < 4) {q : Q} (hq : ∀ j < 4, k.X j q = if j = i then 1 else 0) : s.C q = if cbit y i then 1 else 0 := by
    rw [k.hC,vec hi hq,cform_ei]
  have Aq {i : ℕ} {q : Q} (hq : ∀ j < 4, k.X j q = if j = i then 1 else 0) : A q = if 0 = i then 1 else 0 := by
    rw [← k.X0]; exact hq 0 (by decide)
  have Bq {i : ℕ} {q : Q} (hq : ∀ j < 4, k.X j q = if j = i then 1 else 0) : s.B q = if 1 = i then 1 else 0 := by
    rw [← k.X1]; exact hq 1 (by decide)
  have fb (z : F) (b : Bool) (h : bool z = b) : z = if b then 1 else 0 := by rw [← h]; exact (L.to_field z).symm
  have cases4 {m : ℕ} (hm : m < 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  refine k.toCoords.frame _ _ (fun i hi => ⟨four_lt _ _ _ _,fun q hq m hm => ?_⟩) fun i hi j hj hij => ⟨four_lt _ _ _ _,fun p q hp hq m hm => ?_⟩
  · rw [tabS,four_bit _ _ _ _ m hm]
    rcases cases4 hm with rfl | rfl | rfl | rfl
    · rw [k.W0 _ (p1 q),s.a_sq,Cq hi hq,Aq hq]
      by_cases h : i = 0
      · subst h; cases cbit y 0 <;> simp
      · rw [ite_eq_right (Ne.symm h)]; simp [h]
    · rw [k.W1 _ (p1 q),s.b_sq,Cq hi hq,Bq hq]
      by_cases h : i = 1
      · subst h; cases cbit y 1 <;> simp
      · rw [ite_eq_right (Ne.symm h)]; simp [h]
    · refine fb _ _ ?_
      rw [k.h2,vec hi hq,v1,val_one,lo_bit _ _ (slot_lt _ _)]; rfl
    · refine fb _ _ ?_
      rw [k.h3,vec hi hq,v2,val_one,hi_bit]; rfl
  · rw [tabP,four_bit _ _ _ _ m hm]
    rcases cases4 hm with rfl | rfl | rfl | rfl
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
      have h2 := congrArg bool h1
      rw [L.bool_add,L.bool_add,k.h2,k.h2,k.h2,vec hi hp,vec hj hq] at h2
      have h3 : (fun l : D => k.X l (p*q)) = ei ⟨i,hi⟩ + ei ⟨j,hj⟩ := by
        rw [← vec hi hp,← vec hj hq]; funext l; exact k.X_mul l p q
      rw [h3] at h2
      have h4 := val_two (lo c) ⟨i,hi⟩ ⟨j,hj⟩ hij
      unfold v1 at h2
      rw [h2,lo_bit _ _ (slot_lt _ _)] at h4
      change _ = c.val.testBit (slot i j)
      rw [← h4]
      cases bool (k.W 2 ⁅p,q⁆) <;> cases valQ (form (lo c)) (ei ⟨i,hi⟩) <;> cases valQ (form (lo c)) (ei ⟨j,hj⟩) <;> rfl
    · refine fb _ _ ?_
      have h1 := s.polar (k.W_mul 3) (k.W_t 3 (by decide)) p q
      have h2 := congrArg bool h1
      rw [L.bool_add,L.bool_add,k.h3,k.h3,k.h3,vec hi hp,vec hj hq] at h2
      have h3 : (fun l : D => k.X l (p*q)) = ei ⟨i,hi⟩ + ei ⟨j,hj⟩ := by
        rw [← vec hi hp,← vec hj hq]; funext l; exact k.X_mul l p q
      rw [h3] at h2
      have h4 := val_two (Duo.hi c) ⟨i,hi⟩ ⟨j,hj⟩ hij
      unfold v2 at h2
      rw [h2,hi_bit] at h4
      change _ = c.val.testBit (slot i j + 10)
      rw [← h4]
      cases bool (k.W 3 ⁅p,q⁆) <;> cases valQ (form (Duo.hi c)) (ei ⟨i,hi⟩) <;> cases valQ (form (Duo.hi c)) (ei ⟨j,hj⟩) <;> rfl

end Gruppen2048.Chain.Two.Duo
