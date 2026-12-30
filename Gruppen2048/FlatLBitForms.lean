module
public import Gruppen2048.FlatLGauss

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192


open Binary Mask
abbrev Bits := Fin (2^10)
abbrev Pos := Fin 10

def colN (n : ℕ) := if n < 1 then 0 else if n < 3 then 1 else if n < 6 then 2 else
  3

def rowN (n : ℕ) := n - colN n * (colN n + 1) / 2

theorem pos_ok : ∀ i j : D, i ≤ j →
    slot i.val j.val < 10 ∧ rowN (slot i.val j.val) = i.val ∧ colN (slot i.val j.val) = j.val := by
  decide +kernel

theorem pair_ok' : ∀ n : Pos, colN n.val < 4 ∧ rowN n.val ≤ colN n.val ∧
    slot (rowN n.val) (colN n.val) = n.val := by decide +kernel

def pos (p : Pair 4) : Pos :=
  ⟨slot p.val.1.val p.val.2.val,(pos_ok _ _ p.property).1⟩

def pair (n : Pos) : Pair 4 :=
  ⟨(⟨rowN n.val,lt_of_le_of_lt (pair_ok' n).2.1 (pair_ok' n).1⟩,
    ⟨colN n.val,(pair_ok' n).1⟩),(pair_ok' n).2.1⟩

def positions : Pos ≃ Pair 4 where
  toFun := pair
  invFun := pos
  left_inv n := Fin.ext (pair_ok' n).2.2
  right_inv p := Subtype.ext (Prod.ext (Fin.ext (pos_ok _ _ p.property).2.1)
    (Fin.ext (pos_ok _ _ p.property).2.2))

def form (a : Bits) : Form := fun p _ => field (a.val.testBit (pos p).val)

theorem form_inj : Function.Injective form := by
  intro a b h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 10
  · have hh := congrFun (congrFun h (pair ⟨k,hk⟩)) 0
    have he : pos (pair ⟨k,hk⟩) = ⟨k,hk⟩ := positions.left_inv _
    simpa only [form,he,to_bool] using congrArg bool hh
  rw [Nat.testBit_lt_two_pow (a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 10 ≤ k))),
    Nat.testBit_lt_two_pow (b.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 10 ≤ k)))]

theorem form_surj : Function.Surjective form := by
  apply ((Nat.bijective_iff_injective_and_card _).mpr ⟨form_inj,?_⟩).2
  simp [Form,Factor.Coeff,Vec,F,Nat.card_eq_fintype_card,
    ← Fintype.card_congr positions,Pos,Bits,ZMod.card]

def mon (x : X) (k : Pos) : Bool := bool (x (pair k).val.1) && bool (x (pair k).val.2)
def weight (a : Bits) (k : Pos) := field (a.val.testBit k.val)
def dot (a : Bits) (s : Pos → Bool) : F := ∑ k, weight a k * field (s k)

theorem val_dot (a : Bits) (x : X) : valQ (form a) x = bool (dot a (mon x)) := by
  change bool ((∑ p : Pair 4, (x p.val.1 * x p.val.2) • form a p) 0) = _
  rw [← Equiv.sum_comp positions,Finset.sum_apply]
  apply congrArg bool
  apply Finset.sum_congr rfl
  intro k _
  change x (pair k).val.1 * x (pair k).val.2 * field (a.val.testBit (pos (pair k)).val) = _
  have hh : pos (pair k) = k := positions.left_inv _
  rw [hh,mon,← bool_mul,to_field,mul_comm]
  rfl

theorem flip_bit (i x k : ℕ) :
    (flipAt i x).testBit k = (x.testBit k ^^ decide (i = k)) := by
  induction i generalizing x k with
  | zero =>
    cases k with
    | zero =>
      simp only [flipAt,Nat.testBit_zero,pow_zero]
      split <;> simp_all <;> omega
    | succ k =>
      rw [Nat.testBit_add_one,Nat.testBit_add_one]
      have he : flipAt 0 x / 2 = x/2 := by
        simp only [flipAt,Nat.testBit_zero,pow_zero]
        split <;> simp_all <;> omega
      simp [he]
  | succ i ih =>
    have hh := Nat.ge_two_pow_of_testBit (x := x) (i := i+1)
    have he : flipAt (i+1) x / 2 = flipAt i (x/2) := by
      simp only [flipAt,Nat.testBit_add_one,pow_succ]
      split <;> omega
    cases k with
    | zero =>
      have hz : flipAt (i+1) x % 2 = x%2 := by
        unfold flipAt
        split
        · rename_i h
          have hx := hh h
          rw [pow_succ] at hx ⊢
          omega
        rw [pow_succ]
        omega
      simp [hz]
    | succ k =>
      rw [Nat.testBit_add_one,Nat.testBit_add_one,he,ih]
      simp

theorem field_add (x y : Bool) : field (x ^^ y) = field x + field y := by
  apply bool_inj
  rw [bool_add,to_bool,to_bool,to_bool]

def ctrl (a : Bits) (j : ℕ) := if j < 10 then a.val.testBit j else true

theorem gate_weight (a : Bits) (i j : ℕ) (k : Pos) :
    weight (gate 10 (i,j) a) k = weight a k +
      if i = k.val then field (ctrl a j) else 0 := by
  by_cases hi : i < 10
  · by_cases h : j < 10 ∧ a.val.testBit j = false
    · simp [gate,hi,h.1,h.2,ctrl,field]
    have hc : ctrl a j = true := by unfold ctrl; split <;> simp_all
    simp only [weight,gate,hi,dite_true,h,ite_false,flip_bit,field_add,hc]
    by_cases hk : i = k.val <;> simp [hk,field]
  have hk : i ≠ k.val := fun h => hi (h.symm ▸ k.isLt)
  simp [gate,hi,hk]


open Binary Mask

def pullGate (g : Gate) (s : Pos → Bool) (k : Pos) : Bool :=
  if g.2 = k.val then s k ^^ s ⟨g.1%10,by omega⟩ else s k

def pullWord : Word → (Pos → Bool) → Pos → Bool
  | [], s => s
  | g::gs, s => pullGate g (pullWord gs s)

abbrev B4 := Fin 16
def bits4 (n : B4) (k : D) : Bool := n.val.testBit k.val
def mons (f : D → Bool) (k : Pos) := f (pair k).val.1 && f (pair k).val.2
def shearBits (i j : D) (f : D → Bool) (k : D) :=
  f k ^^ (if i = k then f j else false)

def pack4 (a b c d : Bool) : B4 :=
  ⟨(a.toNat+2*b.toNat+4*c.toNat+8*d.toNat)%16,by omega⟩

theorem packed (f : D → Bool) : bits4 (pack4 (f 0) (f 1) (f 2) (f 3)) = f := by
  funext k
  fin_cases k <;> simp only [Fin.reduceFinMk] <;> generalize f 0 = a <;>
    generalize f 1 = b <;> generalize f 2 = c <;> generalize f 3 = d
  all_goals revert a b c d; decide +kernel

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem bound_shear : ∀ i j : D, ∀ g ∈ shear 4 i.val j.val, g.1 < 10 ∧ g.2 < 10 := by
  decide +kernel

def TestShear (i : D) : Prop :=
  ∀ j : D, i ≠ j → ∀ n : B4, ∀ k : Pos,
    pullWord (shear 4 i.val j.val) (mons (bits4 n)) k = mons (shearBits i j (bits4 n)) k
instance (i : D) : Decidable (TestShear i) := by unfold TestShear; infer_instance

theorem test₀ : TestShear 0 := by decide +kernel


open Binary Mask
set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem test_shear (i : D) : TestShear i := by
  fin_cases i
  · exact test₀
  all_goals decide +kernel

theorem pull_shear {i j : D} (h : i ≠ j) (x : X) :
    pullWord (shear 4 i.val j.val) (mon x) = mon (transv i j h x) := by
  let f (k : D) := bool (x k)
  have he : mon (transv i j h x) = mons (shearBits i j f) := by
    have hh (k : D) : bool (transv i j h x k) = shearBits i j f k := by
      rw [transv_apply,bool_add]
      by_cases hk : i = k <;> simp [hk,shearBits,f,bool]
    funext k
    unfold mon mons
    rw [hh,hh]
  rw [he]
  change pullWord _ (mons f) = _
  rw [← packed f]
  exact funext (test_shear i j h _)


open Binary Mask

theorem dot_gate (a : Bits) (i : Pos) (j : ℕ) (s : Pos → Bool) :
    dot (gate 10 (i.val,j) a) s = dot a s + field (ctrl a j)*field (s i) := by
  unfold dot
  simp only [gate_weight,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_eq_single i]
  · simp
  intro k hk
  simp [show i.val ≠ k.val from fun he => hk (Fin.ext he).symm]

theorem dot_pull (a : Bits) (s : Pos → Bool) (i j : Pos) :
    dot a (pullGate (i.val,j.val) s) = dot a s + weight a j*field (s i) := by
  have he (k : Pos) :
      field (pullGate (i.val,j.val) s k) = field (s k) + if j = k then field (s i) else 0 := by
    by_cases h : j = k
    · subst k
      simp [pullGate,Nat.mod_eq_of_lt i.isLt,field_add]
    simp [pullGate,h,show j.val ≠ k.val from fun e => h (Fin.ext e)]
  unfold dot
  simp only [he,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_eq_single j]
  · simp
  intro k hk
  simp [Ne.symm hk]

theorem dot_word (w : Word) (h : ∀ g ∈ w, g.1 < 10 ∧ g.2 < 10) (a : Bits) (s : Pos → Bool) :
    dot (Mask.act 10 w a) s = dot a (pullWord w s) := by
  induction w generalizing a with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨i,j⟩ := g
    obtain ⟨hi,hj⟩ := h (i,j) (by simp)
    rw [Mask.act,pullWord,ih (fun g hg => h _ (List.mem_cons_of_mem _ hg))]
    rw [dot_gate a ⟨i,hi⟩,dot_pull a _ ⟨i,hi⟩ ⟨j,hj⟩]
    simp [ctrl,weight,hj]

theorem act_shear (a : Bits) {i j : D} (h : i ≠ j) (x : X) :
    valQ (form (Mask.act 10 (shear 4 i.val j.val) a)) x =
      valQ (form a) (transv i j h x) := by
  rw [val_dot,val_dot,dot_word _ (bound_shear i j),pull_shear h]

theorem act_toggle (a : Bits) (i : Pos) (x : X) :
    valQ (form (Mask.act 10 [(i.val,10)] a)) x = (valQ (form a) x ^^ mon x i) := by
  rw [val_dot,val_dot,Mask.act,Mask.act,dot_gate a i,bool_add]
  simp [ctrl,show field true = 1 from rfl]

theorem mon₀ (x : X) : mon x 0 = bool (x 0) := by
  change (bool (x 0) && bool (x 0)) = _
  simp

theorem mon₁ (x : X) : mon x 1 = (bool (x 0) && bool (x 1)) := rfl


open Binary Mask

theorem val_inj (a b : Bits) (h : ∀ x, valQ (form a) x = valQ (form b) x) : a = b := by
  apply form_inj
  apply Third.diag_injective
  funext x
  exact Third.toField_inj (bool_inj (h x))


end Gruppen2048.Flat.L
