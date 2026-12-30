module

public import Gruppen2048.CubicSmallInterClass

/-! Independent sums over consecutive blocks of a binary parameter space.
The upper bits are constants and the lower bits form a smaller chart. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Packed

variable {a b k l q z y : ℕ} {f : ℕ → ℕ}

def window (f : ℕ → ℕ) (k a : ℕ) := ∑ i ∈ Finset.range (2^k), f (2^k * a + i)

def Span (f : ℕ → ℕ) (a l z : ℕ) : Prop := (∑ i ∈ Finset.range l, f (a+i)) = z

theorem Span.join (h : Span f a l z) (g : Span f (a+l) b y) : Span f a (l+b) (z+y) := by
  unfold Span at *
  rw [Finset.sum_range_add,h,← g]
  simp only [Nat.add_assoc]

theorem Span.one (h : f a = z) : Span f a 1 z := by simpa [Span] using h

theorem whole (hk : k ≤ q) (h : Span (window f k) 0 (2^(q-k)) z) :
    (∑ i ∈ Finset.range (2^q), f i) = z := by
  have he (m : ℕ) : (∑ i ∈ Finset.range (2^k*m), f i) =
      ∑ i ∈ Finset.range m, window f k i := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,Finset.sum_range_add,ih,Finset.sum_range_succ,window]
  rw [show 2^q = 2^k * 2^(q-k) by rw [← pow_add,Nat.add_sub_of_le hk],he]
  simpa [Span] using h

def freeze (k a : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | j+2 => if j < k then j+2 else (a.testBit (j-k)).toNat

theorem freeze_lt (k a c : ℕ) : freeze k a c < k+2 := by
  match c with
  | 0 | 1 => simp [freeze]
  | j+2 =>
    rw [freeze]
    split
    · omega
    · cases a.testBit (j-k) <;> simp

theorem at_freeze (c : ℕ) {i : ℕ} (hi : i < 2^k) :
    atBit i (freeze k a c) = atBit (2^k*a+i) c := by
  match c with
  | 0 | 1 => rfl
  | j+2 =>
    rw [freeze,atBit,Nat.testBit_two_pow_mul_add _ hi]
    split
    · rfl
    · cases a.testBit (j-k) <;> rfl

theorem freeze_column (m : ℕ) (cs : List ℕ) {i : ℕ} (hi : i < 2^k) :
    atColumn m i (cs.map (freeze k a)) = atColumn m (2^k*a+i) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons,atColumn,at_freeze _ hi,ih,atColumn]

theorem column_window (n m k a : ℕ) (cs : List ℕ) :
    column n m k (cs.map (freeze k a)) =
      pack n (2^k) (fun i => atColumn m (2^k*a+i) cs) := by
  rw [column_eq]
  · exact pack_congr fun _ hi => freeze_column _ _ hi
  · intro c hc
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
    exact freeze_lt _ _ _

#print axioms whole
#print axioms column_window

end Gruppen2048.Binary.Third.Small.Packed
