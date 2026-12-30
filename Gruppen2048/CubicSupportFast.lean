module

public import Gruppen2048.CubicSupportPack
public import Gruppen2048.CubicSupportTerm

/-! Der Summand eines Codepaares als Rang einer einzigen gepackten Zahl. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Layers Layers.Model Pairing Wide

theorem digits_append (s a b : ℕ) {X : ℕ} (hX : X < 2^(s*a)) (Y : ℕ) :
    digits s (a+b) (X + 2^(s*a) * Y) = digits s a X ++ digits s b Y := by
  induction a generalizing X with
  | zero =>
    have : X = 0 := by simpa using hX
    subst this
    simp [digits]
  | succ a ih =>
    have he : X + 2^(s*(a+1)) * Y = X % 2^s + 2^s * (X / 2^s + 2^(s*a) * Y) := by
      conv_lhs => rw [← Nat.mod_add_div X (2^s)]
      rw [Nat.mul_succ,Nat.pow_add]
      ring
    have hq : X / 2^s < 2^(s*a) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add]
      exact hX
    have hm : X % 2^s < 2^s := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [show a+1+b = (a+b)+1 by omega,digits,digits,he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm,
      Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hm,
      zero_add,ih hq,Nat.shiftRight_eq_div_pow]
    rfl

theorem digits_xor (s n X Y : ℕ) :
    digits s n (X ^^^ Y) = List.zipWith (· ^^^ ·) (digits s n X) (digits s n Y) := by
  induction n generalizing X Y with
  | zero => rfl
  | succ n ih => rw [digits,Nat.xor_mod_two_pow,Nat.shiftRight_xor_distrib,ih]; rfl

/-- Eine Wortliste als eine Zahl. -/
def packList (s : ℕ) (xs : List ℕ) : ℕ := xs.foldr (fun x M => Nat.add x (Nat.mul (2^s) M)) 0

theorem packList_cons (s x : ℕ) (xs : List ℕ) :
    packList s (x :: xs) = x + 2^s * packList s xs := rfl

theorem packList_lt {s : ℕ} {xs : List ℕ} (h : ∀ x ∈ xs, x < 2^s) :
    packList s xs < 2^(s*xs.length) := by
  induction xs with
  | nil => simp [packList]
  | cons x xs ih =>
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [packList_cons,List.length_cons,Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(s*xs.length))]
    calc _ < 2^s + 2^s * packList s xs := Nat.add_lt_add_right h1 _
      _ = 2^s * (packList s xs + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2

theorem digits_pack {s : ℕ} {xs : List ℕ} (h : ∀ x ∈ xs, x < 2^s) :
    digits s xs.length (packList s xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h1 := h x (List.mem_cons_self ..)
    rw [packList_cons,List.length_cons,digits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h1,
      Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt h1,
      zero_add,ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem packList_mul (s t : ℕ) (xs : List ℕ) :
    packList s xs * t = packList s (xs.map (· * t)) := by
  induction xs with
  | nil => exact Nat.zero_mul t
  | cons x xs ih => rw [packList_cons,List.map_cons,packList_cons,← ih]; ring

theorem kron_two (m : ℕ) {y z : ℕ} (hy : y < 2^m) (hz : z < 4) :
    Fold.kron 2 m z y = y * (z % 2 + 2^m * (z / 2)) := by
  have hx : (y <<< m) ^^^ y = y * (1 + 2^m) := by
    have h1 : (2^m * y) ^^^ y = 2^m * y + y := by
      rw [Nat.two_pow_add_eq_or_of_lt hy]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_mul]
      by_cases hi : m ≤ i
      · rw [Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by decide) hi))]; simp
      · simp [hi]
    rw [Nat.shiftLeft_eq,Nat.mul_comm y,h1]; ring
  have hm : y % 2^m = y := Nat.mod_eq_of_lt hy
  simp only [Fold.kron,hm,one_mul,zero_mul,Nat.shiftLeft_zero,Nat.xor_zero]
  have hc : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · have a : Nat.testBit 0 1 = false := by decide
    have b : Nat.testBit 0 0 = false := by decide
    simp [a,b]
  · have a : Nat.testBit 1 1 = false := by decide
    have b : Nat.testBit 1 0 = true := by decide
    simp [a,b]
  · have a : Nat.testBit 2 1 = true := by decide
    have b : Nat.testBit 2 0 = false := by decide
    simp [a,b,Nat.shiftLeft_eq]
  · have a : Nat.testBit 3 1 = true := by decide
    have b : Nat.testBit 3 0 = true := by decide
    rw [a,b]
    exact hx.trans (by norm_num)

theorem tensor_two (m : ℕ) (z0 z1 : ℕ) {fs : List ℕ} (hl : fs.length = m) :
    tensorWords 2 m [z0,z1] fs = fs.map (Fold.kron 2 m z0) ++ fs.map (Fold.kron 2 m z1) := by
  apply List.ext_getElem
  · simp [tensorWords,hl]; omega
  intro i h1 h2
  have hi : i < 2*m := by simpa [tensorWords] using h1
  simp only [tensorWords,List.getElem_map,List.getElem_range]
  by_cases h : i < m
  · rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,
      List.getElem_append_left (by simpa [hl] using h),List.getElem_map,
      getElem!_pos fs i (hl.symm ▸ h)]
    rfl
  · have hd : i / m = 1 := by
      rw [Nat.div_eq_iff (by omega)]; omega
    have hr : i % m = i - m := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [hd,hr,List.getElem_append_right (by simp [hl]; omega),List.getElem_map]
    simp only [List.length_map,hl]
    rw [getElem!_pos fs (i-m) (by omega)]
    rfl

theorem delta_zip {m : ℕ} {xs : List ℕ} (h : xs.length = m) :
    deltaWords m xs = List.zipWith (· ^^^ ·) xs ((List.range m).map (2^·)) := by
  apply List.ext_getElem
  · simp [deltaWords,h]
  intro i h1 h2
  have hi : i < m := by simpa [deltaWords] using h1
  simp only [deltaWords,List.getElem_map,List.getElem_range,List.getElem_zipWith]
  rw [getElem!_pos xs i (h.symm ▸ hi)]

theorem digits_blocks (s a b : ℕ) {A B I : ℕ} (u : ℕ) (hA : A < 2^(s*a)) (hB : B < 2^(s*a))
    (hI : I < 2^(s*(a+a))) :
    digits s ((a+a)+b) (((A + 2^(s*a) * B) ^^^ I) + 2^(s*(a+a)) * u) =
      List.zipWith (· ^^^ ·) (digits s a A ++ digits s a B) (digits s (a+a) I) ++ digits s b u := by
  have hX : A + 2^(s*a) * B < 2^(s*(a+a)) := by
    calc _ < 2^(s*a) + 2^(s*a) * B := Nat.add_lt_add_right hA _
      _ = 2^(s*a) * (B + 1) := by ring
      _ ≤ 2^(s*a) * 2^(s*a) := Nat.mul_le_mul_left _ hB
      _ = _ := by rw [← Nat.pow_add,← Nat.mul_add]
  rw [digits_append _ _ _ (Nat.xor_lt_two_pow hX hI),digits_xor,digits_append _ _ _ hA]

/-- Die gepackte Matrix eines Summanden. -/
def matrix (f u t0 t1 : ℕ) : ℕ :=
  Nat.add (Nat.xor (Nat.add (Nat.mul f t0) (Nat.mul (2^(42*21)) (Nat.mul f t1)))
    0x800000000010000000000200000000004000000000080000000001000000000020000000000400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000001000000000020000000000400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000001000000000020000000000400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000001)
    (Nat.mul (2^(42*(21+21))) u)

def ones66 : ℕ := ones 42 66

def count (n r : ℕ) : ℕ := Nat.pow 2 (Nat.sub n r)

/-- Anzahl der Lösungen aus der gepackten Matrix. -/
def quick (o f : ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  count 42 (packGo o 42 0x40000000000 66 (matrix f x.2.2 x.1 x.2.1))

theorem linear_count (n : ℕ) (ws : List ℕ) : linearValue n ws = count n (boundedRank n ws) := rfl

theorem quick_eq {d : ℕ} {ps : Places} {gs : List ℕ} (hp : GoodPlaces d 21 ps) {f u : ℕ} {ms : List ℕ}
    (hf : f = packList 42 (coeffWords ps gs)) (hu : digits 42 24 u = ms)
    {z0 z1 : ℕ} (h0 : z0 < 4) (h1 : z1 < 4) :
    quick (ones 42 66) f (z0 % 2 + 2^21 * (z0 / 2),z1 % 2 + 2^21 * (z1 / 2),u) =
      linearValue 42 (differences 2 21 ps gs [z0,z1] ++ ms) := by
  let fs := coeffWords ps gs
  have hl : fs.length = 21 := by simp [fs,coeffWords,hp.1]
  have hb : ∀ x ∈ fs, x < 2^21 := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact productWord_bound hp _ _
  have key (z : ℕ) (hz : z < 4) : (∀ x ∈ fs.map (Fold.kron 2 21 z), x < 2^42) ∧
      f * (z % 2 + 2^21 * (z / 2)) = packList 42 (fs.map (Fold.kron 2 21 z)) := by
    constructor
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rw [kron_two 21 (hb y hy) hz]
      have h2 : z % 2 + 2^21 * (z / 2) ≤ 1 + 2^21 := by omega
      have h3 := hb y hy
      calc _ ≤ y * (1 + 2^21) := Nat.mul_le_mul_left _ h2
        _ ≤ (2^21-1) * (1 + 2^21) := Nat.mul_le_mul_right _ (by omega)
        _ < _ := by norm_num
    · rw [hf,packList_mul]
      exact congrArg _ (List.map_congr_left fun y hy => (kron_two 21 (hb y hy) hz).symm)
  obtain ⟨b0,e0⟩ := key z0 h0
  obtain ⟨b1,e1⟩ := key z1 h1
  have l0 : (fs.map (Fold.kron 2 21 z0)).length = 21 := by rw [List.length_map,hl]
  have l1 : (fs.map (Fold.kron 2 21 z1)).length = 21 := by rw [List.length_map,hl]
  have c0 := packList_lt b0
  have c1 := packList_lt b1
  rw [l0] at c0
  rw [l1] at c1
  let I := 0x800000000010000000000200000000004000000000080000000001000000000020000000000400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000001000000000020000000000400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000001000000000020000000000400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000001
  have hI : I < 2^(42*(21+21)) := by decide +kernel
  have hdI : digits 42 (21+21) I = (List.range 42).map (2^·) := by decide +kernel
  have d0 := digits_pack b0
  have d1 := digits_pack b1
  rw [l0,← e0] at d0
  rw [l1,← e1] at d1
  rw [← e0] at c0
  rw [← e1] at c1
  have hh := digits_blocks 42 21 24 u c0 c1 hI
  rw [d0,d1,hdI,hu,← tensor_two 21 z0 z1 hl,← delta_zip (by simp [tensorWords])] at hh
  have hM : digits 42 66 (matrix f u (z0 % 2 + 2^21 * (z0 / 2)) (z1 % 2 + 2^21 * (z1 / 2))) =
      differences 2 21 ps gs [z0,z1] ++ ms := hh
  have hr := packGo_rank (s := 42) (by decide) (le_refl 66)
    (matrix f u (z0 % 2 + 2^21 * (z0 / 2)) (z1 % 2 + 2^21 * (z1 / 2)))
  rw [hM] at hr
  have h42 : (0x40000000000 : ℕ) = 2^42 := by norm_num
  rw [linear_count,quick,h42]
  exact congrArg (count 42) hr

/-! ### Die Tafel der Produktwörter -/

def look (T a b : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul 21 (Nat.add a (Nat.mul 64 b)))) 0x200000

/-- Die gepackten Koeffizientenwörter aus der Tafel. -/
def coeffPack (T : ℕ) (ps : Places) (gs : List ℕ) : ℕ :=
  ps.foldr (fun p M => Nat.add (look T gs[p.1]! gs[p.2]!) (Nat.mul 0x40000000000 M)) 0

def lookOk (T : ℕ) (ps : Places) (b : ℕ) : Bool :=
  (List.range 64).all fun a => Nat.beq (look T a b) (productWord ps a b)

theorem coeffPack_eq {T : ℕ} {ps qs : Places}
    (hT : (List.range 64).all (lookOk T ps) = true) {gs : List ℕ} (hl : gs.length = 6)
    (hg : ∀ x ∈ gs, x < 64) (hq : ∀ p ∈ qs, p.1 < 6 ∧ p.2 < 6) :
    coeffPack T qs gs = packList 42 (qs.map fun p => productWord ps gs[p.1]! gs[p.2]!) := by
  have hb (i : ℕ) (hi : i < 6) : gs[i]! < 64 := by
    rw [getElem!_pos gs i (hl.symm ▸ hi)]; exact hg _ (List.getElem_mem _)
  induction qs with
  | nil => rfl
  | cons p qs ih =>
    obtain ⟨h1,h2⟩ := hq p (List.mem_cons_self ..)
    have he : look T gs[p.1]! gs[p.2]! = productWord ps gs[p.1]! gs[p.2]! :=
      Nat.beq_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hT _ (List.mem_range.mpr (hb _ h2)))
        _ (List.mem_range.mpr (hb _ h1)))
    have hi := ih fun p hp => hq p (List.mem_cons_of_mem _ hp)
    rw [List.map_cons,packList_cons,← hi,← he]
    rfl

#print axioms quick_eq
#print axioms coeffPack_eq

end Gruppen2048.Binary.Third.Support
