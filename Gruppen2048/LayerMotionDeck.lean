module

public import Gruppen2048.LayerGeneratorChange

/-! Rechenwörter für die Erzeugertests und ihre Interpretation. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Third.Support

structure Legal (r : Next A k) (t : Sheet r) : Prop where
  normal : Normal t
  law : defectLaw r t

theorem Seed.legal (s : Seed r) : Legal r s.t := ⟨s.norm,s.law⟩

theorem Legal.add {t u : Sheet r} (ht : Legal r t) (hu : Legal r u) :
    Legal r (t+u) := by
  refine ⟨⟨fun x => by simp [ht.normal.left,hu.normal.left],
    fun x => by simp [ht.normal.right,hu.normal.right]⟩,?_⟩
  intro x y z
  simp only [Pi.add_apply,map_add,← ht.law x y z,← hu.law x y z,diff]
  abel

theorem Legal.bumped {t : Sheet r} (ht : Legal r t) (q : Pair d → Vec k) :
    Legal r (bump r t q) := by
  let v : Sheet r := fun x y => carrierInc r.T (bil q x.2 y.2)
  change Legal r (t+v)
  apply ht.add
  have hz : (1 : Twist A.s).2 = 0 := rfl
  refine ⟨⟨fun x => by simp [v,hz,bil],fun x => by simp [v,hz,bil]⟩,?_⟩
  intro x y z
  have h0 := (standardLayers r.T).proj_inc
  have hm (x y : Twist A.s) : (x*y).2 = x.2+y.2 := rfl
  have hc : carrierProj r.T (v y z) = 0 := h0 _
  rw [hc,map_zero,map_zero]
  simp only [diff,v,hm,bil,Pi.add_apply,add_mul,mul_add,add_smul,Finset.sum_add_distrib,map_add]
  abel

namespace Fast

abbrev RawWord := ℕ × ℕ
abbrev Function2 := RawWord → RawWord → RawWord

def readH (s : Family d e) (x : RawWord) : Twist s := (unpack e x.1, unpack d x.2)

noncomputable def num {n : ℕ} (x : Vec n) : ℕ :=
  ((Equiv.ofBijective _ (unpack_bijective n)).symm x).val

theorem num_unpack (n x : ℕ) : num (unpack n x) = x % 2^n := by
  let a : Fin (2^n) := ⟨x % 2^n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have he : unpack n x = unpack n a.val := by
    funext i
    simp [a,unpack,Nat.testBit_mod_two_pow,i.isLt]
  rw [he]
  exact congrArg Fin.val ((Equiv.ofBijective _ (unpack_bijective n)).symm_apply_apply a)

theorem pow_unit (i : Fin d) : unpack d (2^i.val) = unit i := by
  funext j
  simp [unpack,Nat.testBit_two_pow,unit,Fin.ext_iff,eq_comm]

def W (x : ℕ) : RawWord := (x,0)
def X (i : Fin d) : RawWord := (0,2^i.val)

theorem readW (s : Family d e) (x : ℕ) :
    readH s (W x) = firstFactor s (unpack e x) := by
  rw [readH,W,unpack_zero]; rfl

theorem readX (s : Family d e) (i : Fin d) : readH s (X i) = genH s i := by
  simp only [readH,X,unpack_zero,pow_unit]; rfl

structure Deck where
  T : List ℕ
  C : List (List ℕ)
  cr : List (List ℕ)

namespace Deck

variable (D : Deck)

structure Good (r : Next A k) : Prop where
  ht : Table1 r.T D.T
  hc : Table2 r.C D.C
  hq : Table2 (crossMap A.s) D.cr

def mul (x y : RawWord) : RawWord :=
  (x.1 ^^^ y.1 ^^^ bil2 D.cr x.2 y.2,x.2 ^^^ y.2)

def crossAt (i j : Fin d) := (D.cr[i.val]!)[j.val]!

def sub (x y : RawWord) := cadd D.T x (cneg D.T y)

variable {D} (g : D.Good r)

include g in
theorem Good.mul (x y : RawWord) : readH A.s (D.mul x y) = readH A.s x * readH A.s y := by
  simp only [readH,Deck.mul,unpack_xor,g.hq.apply,crossMap_apply]
  rfl

include g in
theorem Good.crossAt (i j : Fin d) :
    unpack e (D.crossAt i j) = cross A.s (unit i) (unit j) := (g.hq.eq i j).symm

include g in
theorem Good.sub (x y : RawWord) : pr r.T (D.sub x y) = pr r.T x - pr r.T y := by
  rw [Deck.sub,pr_add g.ht,pr_neg g.ht,sub_eq_add_neg]

end Deck

def Represents (r : Next A k) (t : Sheet r) (f : Function2) :=
  ∀ x y, pr r.T (f x y) = t (readH A.s x) (readH A.s y)

#print axioms Legal.bumped
#print axioms Deck.Good.mul

end Fast
end Gruppen2048.Binary.Fourth.Layer
