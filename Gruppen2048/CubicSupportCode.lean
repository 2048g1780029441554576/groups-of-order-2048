module

public import Gruppen2048.CubicSupportPush
public import Gruppen2048.CubicSupportScore

/-! Rechnen mit Codes: bilineare Abbildungen, Elemente des abelschen Kerns
und die vollständige Quadrattafel aus ihren Werten an Basisvektoren. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Layers Layers.Model Pairing Wide

variable {d e k m : ℕ}

def bil2 (cs : List (List ℕ)) (x y : ℕ) : ℕ := applyBits (cs.map fun c => applyBits c y) x

/-- Die Tafel `cs` beschreibt die bilineare Abbildung `b`. -/
structure Table2 (b : Vec d →ₗ[F] Vec e →ₗ[F] Vec k) (cs : List (List ℕ)) : Prop where
  len : cs.length = d
  row : ∀ i : Fin d, (cs[i.val]!).length = e
  eq : ∀ (i : Fin d) (j : Fin e), b (unit i) (unit j) = unpack k (cs[i.val]!)[j.val]!

structure Table1 (S : Vec e →ₗ[F] Vec k) (ss : List ℕ) : Prop where
  len : ss.length = e
  eq : ∀ j : Fin e, S (unit j) = unpack k ss[j.val]!

theorem Table1.apply {S : Vec e →ₗ[F] Vec k} {ss : List ℕ} (h : Table1 S ss) (x : ℕ) :
    unpack k (applyBits ss x) = S (unpack e x) := by
  rw [unpack_applyBits (n := e) h.len]
  simp only [← h.eq,← map_smul,← map_sum]
  rw [vec_units]

theorem Table2.right {b : Vec d →ₗ[F] Vec e →ₗ[F] Vec k} {cs : List (List ℕ)}
    (h : Table2 b cs) (i : Fin d) : Table1 (b (unit i)) cs[i.val]! := ⟨h.row i,h.eq i⟩

theorem Table2.apply {b : Vec d →ₗ[F] Vec e →ₗ[F] Vec k} {cs : List (List ℕ)}
    (h : Table2 b cs) (x y : ℕ) : unpack k (bil2 cs x y) = b (unpack d x) (unpack e y) := by
  rw [bil2,unpack_applyBits (n := d) (by rw [List.length_map,h.len])]
  have hi (i : Fin d) : unpack k (cs.map fun c => applyBits c y)[i.val]! =
      b (unit i) (unpack e y) := by
    rw [map_bang _ (lt_of_lt_of_eq i.isLt h.len.symm),(h.right i).apply]
  simp only [hi]
  conv_rhs => rw [← vec_units (unpack d x),map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,LinearMap.smul_apply]

/-- Die mittlere Schicht als bilineare Abbildung. -/
def crossMap (s : Family d e) : Vec d →ₗ[F] Vec d →ₗ[F] Vec e :=
  LinearMap.mk₂ F (cross s) (cross_add_left s)
    (by
      intro c x y
      rcases scalar_cases c with rfl | rfl
      · simp [cross]
      · simp)
    (cross_add_right s)
    (by
      intro c x y
      rcases scalar_cases c with rfl | rfl
      · simp [cross]
      · simp)

theorem crossMap_apply (s : Family d e) (x y : Vec d) : crossMap s x y = cross s x y := rfl

theorem cross_zero_left (s : Family d e) (y : Vec d) : cross s 0 y = 0 := by simp [cross]

theorem cross_zero_right (s : Family d e) (x : Vec d) : cross s x 0 = 0 := by simp [cross]

section Pairs

variable (S : Vec e →ₗ[F] Vec k) {ss : List ℕ}

/-- Das Element des abelschen Kerns zu einem Codepaar. -/
def pr (p : ℕ × ℕ) : Carrier S := carrierPair S (unpack e p.1) (unpack k p.2)

def cadd (ss : List ℕ) (p q : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 ^^^ q.1,p.2 ^^^ q.2 ^^^ applyBits ss (p.1 &&& q.1))

def cneg (ss : List ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1,p.2 ^^^ applyBits ss p.1)

theorem unpack_land (n x y : ℕ) :
    unpack n (x &&& y) = fun i => unpack n x i * unpack n y i := by
  funext i
  simp only [unpack,Nat.testBit_land]
  cases x.testBit i.val <;> cases y.testBit i.val <;> decide

variable {S} (hS : Table1 S ss)

include hS

theorem pr_add (p q : ℕ × ℕ) : pr S (cadd ss p q) = pr S p + pr S q := by
  apply carrier_ext
  · exact unpack_xor _ _ _
  · change unpack k (p.2 ^^^ q.2 ^^^ applyBits ss (p.1 &&& q.1)) = _
    rw [unpack_xor,unpack_xor,hS.apply,unpack_land]
    rfl

theorem pr_neg (p : ℕ × ℕ) : pr S (cneg ss p) = -pr S p := by
  apply carrier_ext
  · rfl
  · change unpack k (p.2 ^^^ applyBits ss p.1) = -unpack k p.2 - S (unpack e p.1)
    rw [unpack_xor,hS.apply]
    have h2 (a : Vec k) : -a = a := neg_eq_of_add_eq_zero_left (twice a)
    rw [h2,sub_eq_add_neg,h2]

end Pairs

theorem pr_zero (S : Vec e →ₗ[F] Vec k) : pr S (0,0) = 0 := by
  rw [pr,unpack_zero,unpack_zero]; rfl

theorem pr_inc (S : Vec e →ₗ[F] Vec k) (z : ℕ) :
    pr S (0,z) = (standardLayers S).inc (unpack k z) := by
  rw [pr,unpack_zero]; rfl

/-! ### Die Quadrattafel -/

/-- Kreuztafel, `S`, `B` sowie die vorgeschriebenen Werte. -/
structure Codes where
  cs : List (List ℕ)
  ss : List ℕ
  bs : List (List ℕ)
  dl : List ℕ
  el : List (List ℕ)

namespace Codes

variable (D : Codes)

def c (i j : ℕ) : ℕ := (D.cs[i]!)[j]!

def eps (j i : ℕ) : ℕ × ℕ := (D.c j i ^^^ D.c i j,(D.el[i]!)[j]!)

def swapGo (i : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | n+1, x => if x.testBit n then
      cadd D.ss (cadd D.ss (swapGo i n x) (D.eps n i))
        (0,bil2 D.bs (x % 2^n) (D.c n i ^^^ D.c i n) ^^^
          applyBits D.bs[i]! (bil2 D.cs (x % 2^n) (2^n)))
    else swapGo i n x

def tabGo : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | n+1, x => if x.testBit n then
      cadd D.ss (cadd D.ss (cadd D.ss (tabGo n x) (D.c n n,D.dl[n]!)) (cneg D.ss (D.swapGo n n x)))
        (0,bil2 D.bs (x % 2^n ^^^ 2^n) (applyBits D.cs[n]! (x % 2^n)) ^^^
          bil2 D.bs (x % 2^n) (D.c n n))
    else tabGo n x

end Codes

theorem unpack_step (d n x : ℕ) (hn : n < d) : unpack d (x % 2^(n+1)) =
    if x.testBit n then unpack d (x % 2^n) + unit ⟨n,hn⟩ else unpack d (x % 2^n) := by
  have key (i : Fin d) : (x % 2^(n+1)).testBit i.val =
      if i.val = n then x.testBit n else (x % 2^n).testBit i.val := by
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    split
    · next h => rw [h]; simp
    · next h =>
      have : decide (i.val < n+1) = decide (i.val < n) := by
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
      rw [this]
  have hz : (x % 2^n).testBit n = false := by rw [Nat.testBit_mod_two_pow]; simp
  funext i
  rw [unpack,key]
  by_cases h : i.val = n
  · have hi : i = ⟨n,hn⟩ := Fin.ext h
    subst hi
    cases hx : x.testBit n <;> simp [unpack,hz,unit]
  · have hi : (⟨n,hn⟩ : Fin d) ≠ i := fun hh => h (congrArg Fin.val hh).symm
    rw [ite_eq_right h]
    cases hx : x.testBit n <;> simp [unpack,unit,hi]

section Tables

variable {s : Family d e} {S : Vec e →ₗ[F] Vec k} {B : ActionData d e k} {D : Codes}
    {r : Vec d → Carrier S}

theorem swapOf_zero (hr : Squares (standardLayers S) s B r) (z : Vec d) :
    swapOf (standardLayers S) s B r 0 z = 0 := by
  rw [swapOf,hr.zero,cross_zero_right,zero_add,zero_add,sub_self,map_zero,map_zero,
    LinearMap.zero_apply,add_zero,map_zero,add_zero]

/-- Übereinstimmung einer Quadrattafel mit den vorgeschriebenen Werten. -/
structure Matches (s : Family d e) (S : Vec e →ₗ[F] Vec k) (B : ActionData d e k)
    (r : Vec d → Carrier S) (D : Codes) : Prop where
  sq : Squares (standardLayers S) s B r
  cross : Table2 (crossMap s) D.cs
  hS : Table1 S D.ss
  hB : Table2 B D.bs
  diag : ∀ i : Fin d, r (unit i) = pr S (D.c i i,D.dl[i.val]!)
  swap : ∀ i j : Fin d, j < i →
    swapOf (standardLayers S) s B r (unit j) (unit i) = pr S (D.eps j i)

variable (H : Matches s S B r D)

include H

theorem c_ok (i j : Fin d) : unpack e (D.c i j) = Binary.cross s (unit i) (unit j) :=
  (H.cross.eq i j).symm

theorem swapGo_ok (i : Fin d) (n : ℕ) (hn : n ≤ i.val) (x : ℕ) :
    pr S (D.swapGo i n x) =
      swapOf (standardLayers S) s B r (unpack d (x % 2^n)) (unit i) := by
  induction n with
  | zero =>
    rw [Nat.pow_zero,Nat.mod_one,unpack_zero,swapOf_zero H.sq]
    exact pr_zero S
  | succ n ih =>
    have hd : n < d := lt_of_lt_of_le hn i.isLt.le
    rw [unpack_step d n x hd,Codes.swapGo]
    split
    · rw [pr_add H.hS,pr_add H.hS,ih (Nat.le_of_succ_le hn),H.sq.add,H.swap i ⟨n,hd⟩ hn]
      congr 1
      rw [pr_inc,unpack_xor,H.hB.apply,(H.hB.right i).apply,H.cross.apply,unpack_xor,
        c_ok H ⟨n,hd⟩ i,c_ok H i ⟨n,hd⟩,deltaWords_unpack_pow ⟨n,hd⟩]
      rfl
    · exact ih (Nat.le_of_succ_le hn)

theorem tabGo_ok (n : ℕ) (hn : n ≤ d) (x : ℕ) :
    pr S (D.tabGo n x) = r (unpack d (x % 2^n)) := by
  induction n with
  | zero =>
    rw [Nat.pow_zero,Nat.mod_one,unpack_zero,H.sq.zero]
    exact pr_zero S
  | succ n ih =>
    have hd : n < d := hn
    rw [unpack_step d n x hd,Codes.tabGo]
    split
    · let i : Fin d := ⟨n,hd⟩
      rw [pr_add H.hS,pr_add H.hS,pr_add H.hS,pr_neg H.hS,ih hd.le,swapGo_ok H i n le_rfl,
        ← H.diag i,pr_inc,unpack_xor,H.hB.apply,H.hB.apply,unpack_xor,
        (H.cross.right i).apply,deltaWords_unpack_pow i,c_ok H i i]
      have he (x y : Vec d) : r (x+y) = r x + r y + -swapOf (standardLayers S) s B r x y +
          (standardLayers S).inc (B (x+y) (Binary.cross s y x) + B x (Binary.cross s y y)) := by
        rw [swapOf]; abel
      exact (he _ _).symm
    · exact ih hd.le

end Tables

#print axioms tabGo_ok

end Gruppen2048.Binary.Third.Support
