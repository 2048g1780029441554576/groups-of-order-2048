module

public import Gruppen2048.ChainKernMove
public import Gruppen2048.ChainKernSite
public import Gruppen2048.FlatLOrbit

/-! # Karten für d = 4, e = 4

Eine Karte beschreibt (Q,A) durch den Typ (Lage von C zu A und B) und zwei quadratische Formen zu je 10 Bit, zusammen
eine Zahl unter 2^20. Neben Scherungen und Verschiebungen dürfen die beiden Formen gemischt werden. -/

@[expose] public section

namespace Gruppen2048.Chain.Two.Duo

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC
open Gruppen2048.Flat.Mask (Word Gate gate shear shearGroup Orbits)
open Gruppen2048.Flat.L (X D Lin4 valQ form transv Fix bool field mon)

abbrev Bits := Fin (2^20)

/-! ### Zwei Hälften -/

def lo (c : Bits) : L.Bits := ⟨c.val % 2^10,Nat.mod_lt _ (by decide)⟩
def hi (c : Bits) : L.Bits := ⟨c.val / 2^10,Nat.div_lt_of_lt_mul (by have := c.isLt; omega)⟩

theorem lo_bit (c : Bits) (k : ℕ) (hk : k < 10) : (lo c).val.testBit k = c.val.testBit k := by
  change (c.val % 2^10).testBit k = _
  rw [Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and]

theorem hi_bit (c : Bits) (k : ℕ) : (hi c).val.testBit k = c.val.testBit (k+10) := by
  change (c.val / 2^10).testBit k = _
  rw [Nat.testBit_div_two_pow]

theorem halves {c c' : Bits} (h1 : lo c = lo c') (h2 : hi c = hi c') : c = c' := by
  have h1 := congrArg Fin.val h1
  have h2 := congrArg Fin.val h2
  change c.val % 2^10 = c'.val % 2^10 at h1
  change c.val / 2^10 = c'.val / 2^10 at h2
  exact Fin.ext (by omega)

theorem ten {a b : L.Bits} (h : ∀ k < 10, a.val.testBit k = b.val.testBit k) : a = b := by
  refine Fin.ext (Nat.eq_of_testBit_eq fun k => ?_)
  by_cases hk : k < 10
  · exact h k hk
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (not_lt.mp hk))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (not_lt.mp hk)))]

def bitOr (m : ℕ) (x j : ℕ) : Bool := decide (m ≤ j) || x.testBit j

theorem gate_bit {m : ℕ} (g : Gate) (hg : g.1 < m) (x : Fin (2^m)) (k : ℕ) :
    (gate m g x).val.testBit k = (x.val.testBit k ^^ (decide (g.1 = k) && bitOr m x.val g.2)) := by
  rw [gate_val,tilt,bitOr]
  by_cases h : m ≤ g.2 ∨ x.val.testBit g.2 = true
  · rw [ite_eq_left ⟨hg,h⟩,Nat.testBit_xor,Nat.testBit_two_pow]
    have : (decide (m ≤ g.2) || x.val.testBit g.2) = true := by simpa using h
    rw [this,Bool.and_true]
  · rw [ite_eq_right fun e => h e.2]
    have : (decide (m ≤ g.2) || x.val.testBit g.2) = false := by simpa using h
    rw [this,Bool.and_false,Bool.xor_false]

/-- Verschobenes Tor für die obere Hälfte. -/
def up (g : Gate) : Gate := (g.1+10,g.2+10)
def low (g : Gate) : Gate := (g.1,if g.2 = 10 then 20 else g.2)

theorem lo_low (g : Gate) (h1 : g.1 < 10) (h2 : g.2 ≤ 10) (x : Bits) : lo (gate 20 (low g) x) = gate 10 g (lo x) := by
  refine ten fun k hk => ?_
  rw [lo_bit _ k hk,gate_bit _ (by change g.1 < 20; omega),gate_bit _ h1,lo_bit _ k hk]
  congr 2
  unfold bitOr low
  by_cases h : g.2 = 10
  · simp [h]
  · dsimp only; rw [ite_eq_right h,lo_bit _ _ (by omega),decide_eq_false (by omega),decide_eq_false (by omega)]

theorem hi_low (g : Gate) (h1 : g.1 < 10) (x : Bits) : hi (gate 20 (low g) x) = hi x := by
  refine ten fun k hk => ?_
  rw [hi_bit,gate_bit _ (by change g.1 < 20; omega),hi_bit,decide_eq_false (by change ¬ g.1 = _; omega)]; simp

theorem hi_up (g : Gate) (h1 : g.1 < 10) (h2 : g.2 ≤ 10) (x : Bits) : hi (gate 20 (up g) x) = gate 10 g (hi x) := by
  refine ten fun k hk => ?_
  rw [hi_bit,gate_bit _ (by change g.1+10 < 20; omega),gate_bit _ h1,hi_bit]
  congr 1
  unfold bitOr up
  dsimp only
  rw [hi_bit,decide_eq_decide.mpr (show g.1+10 = k+10 ↔ g.1 = k by omega),decide_eq_decide.mpr (show 20 ≤ g.2+10 ↔ 10 ≤ g.2 by omega)]

theorem lo_up (g : Gate) (h1 : g.1 < 10) (x : Bits) : lo (gate 20 (up g) x) = lo x := by
  refine ten fun k hk => ?_
  rw [lo_bit _ k hk,gate_bit _ (by change g.1+10 < 20; omega),lo_bit _ k hk,decide_eq_false (by change ¬ g.1+10 = _; omega)]; simp

theorem act_app (m : ℕ) (v w : Word) (x : Fin (2^m)) : Mask.act m (v ++ w) x = Mask.act m w (Mask.act m v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons g v ih => exact ih _

theorem act_low (w : Word) (h : ∀ g ∈ w, g.1 < 10 ∧ g.2 ≤ 10) (x : Bits) :
    lo (Mask.act 20 (w.map low) x) = Mask.act 10 w (lo x) ∧ hi (Mask.act 20 (w.map low) x) = hi x := by
  induction w generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons g w ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨i1,i2⟩ := ih h.2 (gate 20 (low g) x)
    exact ⟨i1.trans (congrArg _ (lo_low g h.1.1 h.1.2 x)),i2.trans (hi_low g h.1.1 x)⟩

theorem act_up (w : Word) (h : ∀ g ∈ w, g.1 < 10 ∧ g.2 ≤ 10) (x : Bits) :
    hi (Mask.act 20 (w.map up) x) = Mask.act 10 w (hi x) ∧ lo (Mask.act 20 (w.map up) x) = lo x := by
  induction w generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons g w ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨i1,i2⟩ := ih h.2 (gate 20 (up g) x)
    exact ⟨i1.trans (congrArg _ (hi_up g h.1.1 h.1.2 x)),i2.trans (lo_up g h.1.1 x)⟩

/-- Dasselbe Wort auf beiden Hälften. -/
def twice (w : Word) : Word := w.map low ++ w.map up

theorem act_twice (w : Word) (h : ∀ g ∈ w, g.1 < 10 ∧ g.2 ≤ 10) (x : Bits) :
    lo (Mask.act 20 (twice w) x) = Mask.act 10 w (lo x) ∧ hi (Mask.act 20 (twice w) x) = Mask.act 10 w (hi x) := by
  have h1 := act_low w h x
  have h2 := act_up w h (Mask.act 20 (w.map low) x)
  rw [twice,act_app]
  exact ⟨h2.2.trans h1.1,h2.1.trans (congrArg _ h1.2)⟩

def mixA : Word := (List.range 10).map fun k => (k,k+10)
def mixB : Word := (List.range 10).map fun k => (k+10,k)

theorem mixA_bits (n : ℕ) (hn : n ≤ 10) (x : Bits) (k : ℕ) :
    (Mask.act 20 ((List.range n).map fun k => (k,k+10)) x).val.testBit k = (x.val.testBit k ^^ (decide (k < n) && x.val.testBit (k+10))) := by
  induction n generalizing k with
  | zero => simp [Mask.act]
  | succ n ih =>
    rw [List.range_succ,List.map_append,act_app]
    change (gate 20 (n,n+10) _).val.testBit k = _
    rw [gate_bit _ (by change n < 20; omega),ih (by omega),bitOr,ih (by omega)]
    change (_ ^^ (decide (n = k) && (decide (20 ≤ n+10) || (x.val.testBit (n+10) ^^ (decide (n+10 < n) && _))))) = _
    rw [decide_eq_false (show ¬ 20 ≤ n+10 by omega),decide_eq_false (show ¬ n+10 < n by omega)]
    rcases lt_trichotomy k n with h | rfl | h
    · rw [decide_eq_true h,decide_eq_false (show ¬ n = k by omega),decide_eq_true (show k < n+1 by omega)]; simp
    · rw [decide_eq_false (lt_irrefl k),decide_eq_true rfl,decide_eq_true (show k < k+1 by omega)]; simp
    · rw [decide_eq_false (show ¬ k < n by omega),decide_eq_false (show ¬ n = k by omega),decide_eq_false (show ¬ k < n+1 by omega)]; simp

theorem mixB_bits (n : ℕ) (hn : n ≤ 10) (x : Bits) (k : ℕ) :
    (Mask.act 20 ((List.range n).map fun k => (k+10,k)) x).val.testBit k = (x.val.testBit k ^^ (decide (10 ≤ k ∧ k < n+10) && x.val.testBit (k-10))) := by
  induction n generalizing k with
  | zero => rw [decide_eq_false (by omega)]; simp [Mask.act]
  | succ n ih =>
    rw [List.range_succ,List.map_append,act_app]
    change (gate 20 (n+10,n) _).val.testBit k = _
    rw [gate_bit _ (by change n+10 < 20; omega),ih (by omega),bitOr,ih (by omega)]
    change (_ ^^ (decide (n+10 = k) && (decide (20 ≤ n) || (x.val.testBit n ^^ (decide (10 ≤ n ∧ n < n+10) && _))))) = _
    rw [decide_eq_false (show ¬ 20 ≤ n by omega),decide_eq_false (show ¬ (10 ≤ n ∧ n < n+10) by omega)]
    by_cases h : n+10 = k
    · subst h
      rw [decide_eq_false (by omega),decide_eq_true rfl,decide_eq_true (by omega),Nat.add_sub_cancel]; simp
    · have e : decide (10 ≤ k ∧ k < n+10) = decide (10 ≤ k ∧ k < n+1+10) := decide_eq_decide.mpr (by omega)
      rw [decide_eq_false h,e]; simp

/-! ### Werte -/

/-- C als Linearform in den Koordinaten. -/
def cform (y : Typ) (x : X) : F := if y = 0 then x 0 else if y = 1 then x 0 + x 1 else x 0 + x 2

def v1 (c : Bits) (x : X) : Bool := valQ (form (lo c)) x
def v2 (c : Bits) (x : X) : Bool := valQ (form (hi c)) x

theorem same_vals {c c' : Bits} (h1 : ∀ x, v1 c x = v1 c' x) (h2 : ∀ x, v2 c x = v2 c' x) : c = c' :=
  halves (L.val_inj _ _ h1) (L.val_inj _ _ h2)

theorem val_xor {a b c : L.Bits} (h : ∀ k < 10, c.val.testBit k = (a.val.testBit k ^^ b.val.testBit k)) (x : X) :
    valQ (form c) x = (valQ (form a) x ^^ valQ (form b) x) := by
  rw [L.val_dot,L.val_dot,L.val_dot,← L.bool_add]
  congr 1
  unfold L.dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold L.weight
  rw [h k.val k.isLt,L.field_add]; ring

theorem mixA_val (c : Bits) (x : X) : v1 (Mask.act 20 mixA c) x = (v1 c x ^^ v2 c x) ∧ v2 (Mask.act 20 mixA c) x = v2 c x := by
  constructor
  · refine val_xor (fun k hk => ?_) x
    rw [lo_bit _ k hk,mixA,mixA_bits 10 le_rfl,lo_bit _ k hk,hi_bit,decide_eq_true hk,Bool.true_and]
  · refine congrArg (fun a => valQ (form a) x) (ten fun k hk => ?_)
    rw [hi_bit,mixA,mixA_bits 10 le_rfl,hi_bit,decide_eq_false (by omega)]; simp

theorem mixB_val (c : Bits) (x : X) : v1 (Mask.act 20 mixB c) x = v1 c x ∧ v2 (Mask.act 20 mixB c) x = (v2 c x ^^ v1 c x) := by
  constructor
  · refine congrArg (fun a => valQ (form a) x) (ten fun k hk => ?_)
    rw [lo_bit _ k hk,mixB,mixB_bits 10 le_rfl,lo_bit _ k hk,decide_eq_false (by omega)]; simp
  · refine val_xor (fun k hk => ?_) x
    rw [hi_bit,mixB,mixB_bits 10 le_rfl,lo_bit _ k hk,hi_bit,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel]

/-- Verschiebung der unteren Form um CA und CB. -/
def rawA (y : Typ) : Word := if y = 0 then [(0,10)] else if y = 1 then [(0,10),(1,10)] else [(0,10),(3,10)]
def rawB (y : Typ) : Word := if y = 0 then [(1,10)] else if y = 1 then [(1,10),(2,10)] else [(1,10),(4,10)]

variable (y : Typ)

theorem toggle_two (a : L.Bits) (i j : L.Pos) (x : X) :
    valQ (form (Mask.act 10 [(i.val,10),(j.val,10)] a)) x = ((valQ (form a) x ^^ mon x i) ^^ mon x j) := by
  rw [show Mask.act 10 [(i.val,10),(j.val,10)] a = Mask.act 10 [(j.val,10)] (Mask.act 10 [(i.val,10)] a) from rfl,
    L.act_toggle,L.act_toggle]

theorem sq_self (z : F) : z*z = z := by rcases scalar_cases z with rfl | rfl <;> rfl

theorem val_rawA (a : L.Bits) (x : X) : valQ (form (Mask.act 10 (rawA y) a)) x = (valQ (form a) x ^^ bool (cform y x * x 0)) := by
  have m0 : mon x 0 = bool (x 0) := L.mon₀ x
  fin_cases y
  · exact (L.act_toggle a 0 x).trans (by rw [m0]; simp [cform,sq_self])
  · refine (toggle_two a 0 1 x).trans ?_
    rw [m0,L.mon₁]; simp [cform,add_mul,sq_self,L.bool_add,L.bool_mul,Bool.and_comm]
  · refine (toggle_two a 0 3 x).trans ?_
    rw [m0,show mon x 3 = (bool (x 0) && bool (x 2)) from rfl]; simp [cform,add_mul,sq_self,L.bool_add,L.bool_mul,Bool.and_comm]

theorem val_rawB (a : L.Bits) (x : X) : valQ (form (Mask.act 10 (rawB y) a)) x = (valQ (form a) x ^^ bool (cform y x * x 1)) := by
  fin_cases y
  · exact (L.act_toggle a 1 x).trans (by rw [L.mon₁]; simp [cform,L.bool_mul])
  · refine (toggle_two a 1 2 x).trans ?_
    rw [L.mon₁,show mon x 2 = (bool (x 1) && bool (x 1)) from rfl]; simp [cform,add_mul,sq_self,L.bool_add,L.bool_mul]
  · refine (toggle_two a 1 4 x).trans ?_
    rw [L.mon₁,show mon x 4 = (bool (x 1) && bool (x 2)) from rfl]; simp [cform,add_mul,L.bool_add,L.bool_mul,Bool.and_comm]

def shiftA : Word := (rawA y).map low
def shiftB : Word := (rawB y).map low

theorem shiftA_val (c : Bits) (x : X) : v1 (Mask.act 20 (shiftA y) c) x = (v1 c x ^^ bool (cform y x * x 0)) ∧ v2 (Mask.act 20 (shiftA y) c) x = v2 c x := by
  obtain ⟨h1,h2⟩ := act_low (rawA y) (by revert y; decide) c
  exact ⟨(congrArg (fun a => valQ (form a) x) h1).trans (val_rawA y _ x),congrArg (fun a => valQ (form a) x) h2⟩

theorem shiftB_val (c : Bits) (x : X) : v1 (Mask.act 20 (shiftB y) c) x = (v1 c x ^^ bool (cform y x * x 1)) ∧ v2 (Mask.act 20 (shiftB y) c) x = v2 c x := by
  obtain ⟨h1,h2⟩ := act_low (rawB y) (by revert y; decide) c
  exact ⟨(congrArg (fun a => valQ (form a) x) h1).trans (val_rawB y _ x),congrArg (fun a => valQ (form a) x) h2⟩

def shear2 (i j : D) : Word := twice (shear 4 i.val j.val)

theorem shear_val (c : Bits) {i j : D} (h : i ≠ j) (x : X) :
    v1 (Mask.act 20 (shear2 i j) c) x = v1 c (transv i j h x) ∧ v2 (Mask.act 20 (shear2 i j) c) x = v2 c (transv i j h x) := by
  obtain ⟨h1,h2⟩ := act_twice (shear 4 i.val j.val) (fun g hg => have := L.bound_shear i j g hg; ⟨this.1,this.2.le⟩) c
  exact ⟨(congrArg (fun a => valQ (form a) x) h1).trans (L.act_shear _ h x),(congrArg (fun a => valQ (form a) x) h2).trans (L.act_shear _ h x)⟩

/-! ### Bahnen -/

def mixes : List Word := [shiftA y,shiftB y,mixA,mixB]

def genes : List Word := (shearGroup 4 y.rank).map twice ++ ((if y = 1 then [] else [shear2 1 0]) ++ mixes y)

abbrev Cell := Orbits 20 (genes y)

def orbit (a : Bits) : Cell y := Quot.mk _ a

theorem same (a : Bits) {g : Word} (h : g ∈ genes y) : orbit y a = orbit y (Mask.act 20 g a) := Quot.sound ⟨g,h,rfl⟩

theorem mem_shear {i j : D} (hi : y.rank ≤ i.val) (hne : i ≠ j) : shear2 i j ∈ genes y := by
  have : ∀ y : Typ, ∀ i j : D, y.rank ≤ i.val → i ≠ j → shear 4 i.val j.val ∈ shearGroup 4 y.rank := by decide +kernel
  exact List.mem_append_left _ (List.mem_map_of_mem (this y i j hi hne))

/-- Kombination der vier Werte V₁, V₂, CA, CB. -/
def comb (c : Bits) (x : X) (r : ℕ) : Bool :=
  (r.testBit 0 && v1 c x) ^^ (r.testBit 1 && v2 c x) ^^ (r.testBit 2 && bool (cform y x * x 0)) ^^ (r.testBit 3 && bool (cform y x * x 1))

theorem comb_xor (c : Bits) (x : X) (r s : ℕ) : comb y c x (r ^^^ s) = (comb y c x r ^^ comb y c x s) := by
  unfold comb
  simp only [Nat.testBit_xor]
  generalize v1 c x = a; generalize v2 c x = b
  generalize bool (cform y x * x 0) = p; generalize bool (cform y x * x 1) = q
  generalize r.testBit 0 = r0; generalize r.testBit 1 = r1; generalize r.testBit 2 = r2; generalize r.testBit 3 = r3
  generalize s.testBit 0 = s0; generalize s.testBit 1 = s1; generalize s.testBit 2 = s2; generalize s.testBit 3 = s3
  cases a <;> cases b <;> cases p <;> cases q <;> simp <;> cases r0 <;> cases r1 <;> cases r2 <;> cases r3 <;> simp

def step (o : ℕ) (t : ℕ × ℕ) : ℕ × ℕ :=
  if o = 0 then (t.1 ^^^ 4,t.2) else if o = 1 then (t.1 ^^^ 8,t.2) else if o = 2 then (t.1 ^^^ t.2,t.2) else (t.1,t.2 ^^^ t.1)

def route : List (List ℕ) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[3],[],[],[0,3,0,3],[0,3,0],[],[],[1,3,1,3],[1,3,1],[],[],[0,1,3,0,1,3],[0,1,3,0,1],[],[2,3,2],[],[3,2],[],[0,2,3,2],[],[0,3,2],[],[1,2,3,2],[],[1,3,2],[],[0,1,2,3,2],[],[0,1,3,2],[],[2,3],[2],[],[],[0,2,3,0],[3,0,3,2],[],[],[1,2,3,1],[3,1,3,2],[],[],[0,1,2,3,0,1],[3,0,1,3,2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0],[3,0],[],[],[3,0,3],[0,3],[],[],[0,1,3,1,3],[1,3,0,1],[],[],[1,3,0,1,3],[0,1,3,1],[],[2,3,0,2],[],[3,0,2],[],[3,0,2,3],[],[0,3,0,2],[],[1,2,3,0,2],[],[1,3,0,2],[],[1,3,0,2,3],[],[0,1,3,0,2],[],[2,3,0],[0,2],[],[],[0,2,3],[2,3,0,3],[],[],[1,2,3,0,1],[0,3,1,3,2],[],[],[0,1,2,3,1],[0,3,0,1,3,2],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1],[3,1],[],[],[0,1,3,0,3],[0,3,0,1],[],[],[3,1,3],[1,3],[],[],[0,3,0,1,3],[0,1,3,0],[],[2,3,1,2],[],[3,1,2],[],[0,2,3,1,2],[],[0,3,1,2],[],[3,1,2,3],[],[1,3,1,2],[],[0,3,1,2,3],[],[0,1,3,1,2],[],[2,3,1],[1,2],[],[],[0,2,3,0,1],[1,3,0,3,2],[],[],[1,2,3],[2,3,1,3],[],[],[0,1,2,3,0],[0,2,3,0,1,3],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0,1],[3,0,1],[],[],[1,3,0,3],[0,3,1],[],[],[0,3,1,3],[1,3,0],[],[],[3,0,1,3],[0,1,3],[],[2,3,0,1,2],[],[3,0,1,2],[],[3,0,2,3,1],[],[0,3,0,1,2],[],[3,1,2,3,0],[],[1,3,0,1,2],[],[3,0,1,2,3],[],[0,1,3,0,1,2],[],[2,3,0,1],[0,1,2],[],[],[0,2,3,1],[1,2,3,0,3],[],[],[1,2,3,0],[0,2,3,1,3],[],[],[0,1,2,3],[2,3,0,1,3],[]]

def routeB (a b : ℕ) : Bool := a%4 == 0 || b%4 == 0 || a%4 == b%4 ||
  ((route.getD (16*a+b) []).all (fun o => decide (o < 4)) && (route.getD (16*a+b) []).foldl (fun t o => step o t) (1,2) == (a,b))

theorem route_all : (List.range 16).all (fun a => (List.range 16).all (routeB a)) = true := by decide +kernel

theorem route_ok (a : ℕ) (ha : a < 16) (b : ℕ) (hb : b < 16) (h1 : a%4 ≠ 0) (h2 : b%4 ≠ 0) (h3 : a%4 ≠ b%4) :
    (∀ o ∈ route.getD (16*a+b) [], o < 4) ∧ (route.getD (16*a+b) []).foldl (fun t o => step o t) (1,2) = (a,b) := by
  have := List.all_eq_true.mp (List.all_eq_true.mp route_all a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)
  simp only [routeB,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at this
  rcases this with ((h | h) | h) | h
  · exact absurd h h1
  · exact absurd h h2
  · exact absurd h h3
  · exact h

/-- Jede umkehrbare Mischung modulo CA, CB bleibt in der Bahn. -/
theorem orbit_mix (c : Bits) (r s : ℕ) (hr : r < 16) (hs : s < 16) (h1 : r%4 ≠ 0) (h2 : s%4 ≠ 0) (h3 : r%4 ≠ s%4) :
    ∃ b, orbit y c = orbit y b ∧ ∀ x, v1 b x = comb y c x r ∧ v2 b x = comb y c x s := by
  obtain ⟨h4,h5⟩ := route_ok r hr s hs h1 h2 h3
  have main : ∀ (l : List ℕ) (t : ℕ × ℕ) (b : Bits), (∀ o ∈ l, o < 4) → orbit y c = orbit y b →
      (∀ x, v1 b x = comb y c x t.1 ∧ v2 b x = comb y c x t.2) →
      ∃ b, orbit y c = orbit y b ∧ ∀ x, v1 b x = comb y c x (l.foldl (fun t o => step o t) t).1 ∧ v2 b x = comb y c x (l.foldl (fun t o => step o t) t).2 := by
    intro l
    induction l with
    | nil => intro t b _ h h'; exact ⟨b,h,h'⟩
    | cons o l ih =>
      intro t b hl h h'
      rw [List.forall_mem_cons] at hl
      have cA (x) : comb y c x 4 = bool (cform y x * x 0) := by simp [comb,Nat.testBit]
      have cB (x) : comb y c x 8 = bool (cform y x * x 1) := by simp [comb,Nat.testBit]
      have mem {w} (hw : w ∈ mixes y) : w ∈ genes y := List.mem_append_right _ (List.mem_append_right _ hw)
      have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · refine ih _ _ hl.2 (h.trans (same y b (mem (w := shiftA y) (by simp [mixes])))) fun x => ?_
        obtain ⟨e1,e2⟩ := shiftA_val y b x
        exact ⟨by rw [e1,(h' x).1]; exact (congrArg _ (cA x).symm).trans (comb_xor y c x _ _).symm,e2.trans (h' x).2⟩
      · refine ih _ _ hl.2 (h.trans (same y b (mem (w := shiftB y) (by simp [mixes])))) fun x => ?_
        obtain ⟨e1,e2⟩ := shiftB_val y b x
        exact ⟨by rw [e1,(h' x).1]; exact (congrArg _ (cB x).symm).trans (comb_xor y c x _ _).symm,e2.trans (h' x).2⟩
      · refine ih _ _ hl.2 (h.trans (same y b (mem (w := mixA) (by simp [mixes])))) fun x => ?_
        obtain ⟨e1,e2⟩ := mixA_val b x
        exact ⟨by rw [e1,(h' x).1,(h' x).2]; exact (comb_xor y c x _ _).symm,e2.trans (h' x).2⟩
      · refine ih _ _ hl.2 (h.trans (same y b (mem (w := mixB) (by simp [mixes])))) fun x => ?_
        obtain ⟨e1,e2⟩ := mixB_val b x
        exact ⟨e1.trans (h' x).1,by rw [e2,(h' x).1,(h' x).2]; exact (comb_xor y c x _ _).symm⟩
  have := main _ (1,2) c h4 rfl fun x => ⟨by simp [comb,Nat.testBit],by simp [comb,Nat.testBit]⟩
  rwa [h5] at this

theorem orbit_linear (L : Lin4) (hf : Fix y.rank L) (a b : Bits)
    (h1 : ∀ x, v1 b x = v1 a (L x)) (h2 : ∀ x, v2 b x = v2 a (L x)) : orbit y a = orbit y b := by
  let P (M : Lin4) := ∀ u v : Bits, (∀ x, v1 v x = v1 u (M x)) → (∀ x, v2 v x = v2 u (M x)) → orbit y u = orbit y v
  suffices P L from this a b h1 h2
  apply Flat.L.gauss y.rank P _ _ L hf
  · intro u v h1 h2
    exact congrArg (orbit y) (same_vals h1 h2).symm
  intro M i j hne hi hp u v h1 h2
  have hh := hp u (Mask.act 20 (shear2 i j) v) (fun x => by rw [(shear_val v hne x).1,h1]; rfl) (fun x => by rw [(shear_val v hne x).2,h2]; rfl)
  exact hh.trans (same y v (mem_shear y hi hne)).symm

theorem orbit_flip (hy : y ≠ 1) (a b : Bits) (h1 : ∀ x, v1 b x = v1 a (transv 1 0 (by decide) x))
    (h2 : ∀ x, v2 b x = v2 a (transv 1 0 (by decide) x)) : orbit y a = orbit y b := by
  have m : shear2 1 0 ∈ genes y := by rw [genes,ite_eq_right hy]; simp
  have e : Mask.act 20 (shear2 1 0) a = b :=
    same_vals (fun x => by rw [h1]; exact (shear_val a (i := 1) (j := 0) (by decide) x).1) fun x => by
      rw [h2]; exact (shear_val a (i := 1) (j := 0) (by decide) x).2
  exact (same y a m).trans (by rw [e])

/-! ### Karten -/

structure Chart {Q : Type} [Group Q] {A : Q → F} (s : Std Q A) (y : Typ) (c : Bits) extends Coords s 4 4 where
  hC : ∀ q, s.C q = cform y fun i => X i q
  h2 : ∀ q, bool (W 2 (q^2)) = v1 c fun i => X i q
  h3 : ∀ q, bool (W 3 (q^2)) = v2 c fun i => X i q

end Gruppen2048.Chain.Two.Duo
