module

public import Gruppen2048.LayerRootRowGenerators
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.ANF

theorem parity_append (p q : Poly) : parityWord (p ++ q) = parityWord p ^^^ parityWord q := by
  induction p with
  | nil => simp [parityWord]
  | cons a p ih =>
    simp only [List.cons_append,parityWord,ih]
    exact (Nat.xor_assoc ..).symm

variable {d e h : ℕ}

def transfer (b : Spec d e h 1) (p q s t : Word d e) :=
  gate b.T (zero 0) (prod (b.lower p q) (b.lower s t)) 0

theorem splitHigh (b : Spec d e h 1) (p q t : Word d e)
    (a c f g l m n : ℕ)
    (ha : parityWord (b.upper p q 0) = a)
    (hc : parityWord (b.upper (b.mul p q) t 0) = c)
    (hf : parityWord (transfer b p q (b.mul p q) t) = f)
    (hg : parityWord (gate b.C p.2 (b.lower q t) 0) = g)
    (hl : parityWord (b.upper p (b.mul q t) 0) = l)
    (hm : parityWord (b.upper q t 0) = m)
    (hn : parityWord (transfer b p (b.mul q t) q t) = n)
    (he : (a ^^^ c ^^^ f) = (g ^^^ (l ^^^ m ^^^ n))) :
    b.linearHigh p q t := by
  intro i
  rw [Subsingleton.elim i (0 : Fin 1)]
  unfold Spec.upperSum plus
  unfold transfer at hf hn
  simp only [parity_append,ha,hc,hf,hg,hl,hm,hn,he]

#print axioms splitHigh
end Gruppen2048.Binary.Fourth.Layer.ANF
