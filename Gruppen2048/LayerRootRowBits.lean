module

public import Gruppen2048.LayerRootRowSeed

/-! A bit of the natural number records the parity of one monomial.
The positions are unrestricted, so different monomials never collide. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.ANF

variable {n d e h k : ℕ}

def parityWord : Poly → ℕ
  | [] => 0
  | a::p => Nat.xor (Nat.shiftLeft 1 a) (parityWord p)

theorem parity_eval (x : Vec n) (p : Poly) (s : Finset ℕ) (hs : ∀ i ∈ p, i ∈ s) :
    ev x p = ∑ i ∈ s, if (parityWord p).testBit i then mon x i else 0 := by
  induction p with
  | nil => simp [parityWord]
  | cons a p ih =>
    have ha := hs a (List.mem_cons_self ..)
    have hc (i : ℕ) :
        (if (parityWord (a::p)).testBit i then mon x i else 0) =
          (if a = i then mon x i else 0) + (if (parityWord p).testBit i then mon x i else 0) := by
      change (if ((1 <<< a) ^^^ parityWord p).testBit i then mon x i else 0) = _
      rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
      by_cases h : a = i <;> cases ht : (parityWord p).testBit i <;> simp [h,twiceF]
    rw [ev_cons,ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))]
    simp_rw [hc]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos ha]

theorem parity_sound (x : Vec n) {p q : Poly} (h : parityWord p = parityWord q) :
    ev x p = ev x q := by
  let s := p.toFinset ∪ q.toFinset
  rw [parity_eval x p s (by intro i hi; simp [s,hi]),
      parity_eval x q s (by intro i hi; simp [s,hi]),h]

def sameWire (u v : Wires k) := ∀ i, parityWord (u i) = parityWord (v i)

theorem read_same (x : Vec n) {u v : Wires k} (h : sameWire u v) : read x u = read x v :=
  funext fun i => parity_sound x (h i)

def Spec.linearHigh (b : Spec d e h k) (p q t : Word d e) :=
  sameWire (b.upperSum p q (b.mul p q) t)
    (plus (gate b.C p.2 (b.lower q t)) (b.upperSum p (b.mul q t) q t))

#print axioms parity_sound
#print axioms read_same
end Gruppen2048.Binary.Fourth.Layer.ANF
