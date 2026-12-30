module

public import Gruppen2048.CubicFoldPeelBatch

/-! A family of residual matrices can be projected one generator at a time.
When a generator vanishes in the quotient, both halves give the same sum. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Peel

open BitRank

theorem clear_bit (x y : ℕ) :
    clear x y = if y.testBit x.log2 then x ^^^ y else y := by
  by_cases hx : x = 0
  · subst x
    simp [clear,Nat.zero_xor,Nat.ble_eq.mpr (le_refl y)]
  have above (j) (hj : x.log2 < j) : (x ^^^ y).testBit j = y.testBit j := by
    rw [Nat.testBit_xor, Nat.testBit_lt_two_pow ((Nat.log2_lt hx).mp hj), Bool.false_xor]
  unfold clear
  cases hy : y.testBit x.log2 with
  | false =>
    have hbit : (x ^^^ y).testBit x.log2 = true := by
      rw [Nat.testBit_xor, Nat.testBit_log2 hx, hy]; rfl
    have le : y ≤ Nat.xor x y := (Nat.lt_of_testBit _ hy hbit (fun j hj => (above j hj).symm)).le
    rw [Nat.ble_eq.mpr le]
    rfl
  | true =>
    have hbit : (x ^^^ y).testBit x.log2 = false := by
      rw [Nat.testBit_xor, Nat.testBit_log2 hx, hy]; rfl
    have hn : Nat.ble y (Nat.xor x y) = false :=
      Bool.eq_false_iff.mpr (fun h => (Nat.lt_of_testBit _ hbit hy above).not_ge (Nat.ble_eq.mp h))
    rw [hn]
    rfl

theorem clear_xor (x y z : ℕ) : clear x (y ^^^ z) = clear x y ^^^ clear x z := by
  rw [clear_bit,clear_bit,clear_bit,Nat.testBit_xor]
  have commute (a b c : ℕ) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
    rw [← Nat.xor_assoc,Nat.xor_comm a b,Nat.xor_assoc]
  cases y.testBit x.log2 <;> cases z.testBit x.log2 <;>
    simp [commute,Nat.xor_comm]
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem project_xor (ps : List ℕ) (y z : ℕ) :
    project ps (y ^^^ z) = project ps y ^^^ project ps z := by
  induction ps generalizing y z with
  | nil => rfl
  | cons p ps ih =>
    change project ps (clear p (y ^^^ z)) = project ps (clear p y) ^^^ project ps (clear p z)
    rw [clear_xor,ih]

abbrev Rows := List ℕ

def plus (u v : Rows) := List.zipWith Nat.xor u v

def proj (ps : List ℕ) (u : Rows) := u.map (project ps)

theorem proj_plus (ps : List ℕ) (u v : Rows) :
    proj ps (plus u v) = plus (proj ps u) (proj ps v) := by
  induction u generalizing v with
  | nil => rfl
  | cons x xs ih =>
    cases v with
    | nil => rfl
    | cons y ys =>
      exact congrArg₂ List.cons (project_xor ps x y) (ih ys)

def fan : List Rows → Rows → List Rows
  | [], u => [u]
  | g :: gs, u => fan gs u ++ fan gs (plus u g)

theorem project_fan (ps : List ℕ) (gs : List Rows) (u : Rows) :
    (fan gs u).map (proj ps) = fan (gs.map (proj ps)) (proj ps u) := by
  induction gs generalizing u with
  | nil => rfl
  | cons g gs ih => rw [fan,List.map_append,List.map_cons,fan,ih,ih,proj_plus]

def weigh (n : ℕ) (u : Rows) := 2 ^ (n - bitRank u)

def tally (n : ℕ) : List Rows → Rows → ℕ
  | [], u => weigh n u
  | g :: gs, u =>
    let v := plus u g
    if v == u then 2 * tally n gs u else tally n gs u + tally n gs v

theorem tally_eq (n : ℕ) (gs : List Rows) (u : Rows) :
    tally n gs u = ((fan gs u).map (weigh n)).sum := by
  induction gs generalizing u with
  | nil => simp [tally,fan]
  | cons g gs ih =>
    rw [tally,fan,List.map_append,List.sum_append,← ih,← ih]
    dsimp only
    split
    · next h => rw [eq_of_beq h,two_mul]
    · rfl

structure Cube where
  fixed : ℕ
  start : Rows
  dirs : List Rows

def Cube.expand (c : Cube) := (fan c.dirs c.start).map fun u => (c.fixed,u)

def Cube.sum (c : Cube) (b : ℕ) (ps : Rows) :=
  tally (b - (c.fixed + ps.length)) (c.dirs.map (proj ps)) (proj ps c.start)

theorem Cube.sum_eq (c : Cube) (b : ℕ) (ps : Rows) :
    c.sum b ps = (c.expand.map (score b ps)).sum := by
  rw [Cube.sum,tally_eq,← project_fan,List.map_map,Cube.expand,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  simp [score,weigh,proj,Nat.sub_sub,Nat.add_assoc]

end Gruppen2048.Binary.Third.Pairing.Fold.Peel
