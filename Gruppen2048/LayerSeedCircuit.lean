module

public import Gruppen2048.LayerCircuit

/-! Symbolische Auswertung der drei Schichten eines Startpunkts. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.ANF

open Third Third.Pairing

variable {d e h k n : ℕ} {A : Datum d e h} {r : Next A k}

def crossP (rows : Sparse.Rows d e) (u v : Wires d) : Wires e :=
  fun i => (rows i).foldr (fun p a => times (u p.val.1) (v p.val.2) ++ a) []

theorem read_cross (x : Vec n) (rows : Sparse.Rows d e) (u v : Wires d) :
    read x (crossP rows u v) = Sparse.ev rows (read x u) (read x v) := by
  funext i
  unfold read crossP Sparse.ev Sparse.evalRow
  induction rows i with
  | nil => rfl
  | cons p l ih => simp only [List.foldr_cons,ev_plus,ev_times,ih]

structure Spec (d e h k : ℕ) where
  rows : Sparse.Rows d e
  S : Forms (Fin 0 ⊕ Fin e) h
  B : Forms (Fin d ⊕ Fin e) h
  T : Forms (Fin 0 ⊕ Fin h) k
  C : Forms (Fin d ⊕ Fin h) k
  z : Forms (Pin d e) h
  u : Forms (Pin d e) k

namespace Spec

variable (b : Spec d e h k)

structure Valid (r : Next A k) : Prop where
  cr : ∀ x y, cross A.s x y = Sparse.ev b.rows x y
  sq : ∀ (w : Fin (2^e)) i, applyGate b.S 0 (unpack e w.val) i = A.S (unpack e w.val) i
  ac : ∀ (v : Fin (2^d)) (w : Fin (2^e)) i, applyGate b.B (unpack d v.val) (unpack e w.val) i =
    A.B (unpack d v.val) (unpack e w.val) i
  sq' : ∀ (w : Fin (2^h)) i, applyGate b.T 0 (unpack h w.val) i = r.T (unpack h w.val) i
  ac' : ∀ (v : Fin (2^d)) (w : Fin (2^h)) i, applyGate b.C (unpack d v.val) (unpack h w.val) i =
    r.C (unpack d v.val) (unpack h w.val) i

def mul (p q : Word d e) : Word d e :=
  (plus (plus p.1 q.1) (crossP b.rows p.2 q.2),plus p.2 q.2)

def lower (p q : Word d e) := out b.z p q
def upper (p q : Word d e) := out b.u p q

def upperSum (p q s t : Word d e) : Wires k :=
  plus (plus (b.upper p q) (b.upper s t))
    (gate b.T (zero 0) (prod (b.lower p q) (b.lower s t)))

def term (r : Next A k) (p q : Twist A.s) : Third.Carrier r.T :=
  carrierPair r.T (answer A.s b.z p q) (answer A.s b.u p q)

variable {b} (hb : b.Valid r) (x : Vec n)

namespace Valid

include hb

theorem mul_eq (p q : Word d e) :
    word A.s x (b.mul p q) = word A.s x p * word A.s x q := by
  refine Prod.ext ?_ (read_plus _ _ _)
  change read x (plus (plus p.1 q.1) _) =
    read x p.1 + read x q.1 + cross A.s (read x p.2) (read x q.2)
  rw [read_plus,read_plus,read_cross,hb.cr]

theorem S_eq (p : Wires e) : read x (gate b.S (zero 0) p) = A.S (read x p) := by
  rw [read_gate,read_zero]
  obtain ⟨i,hi⟩ := (unpack_bijective e).2 (read x p)
  rw [← hi]; exact funext (hb.sq i)

theorem T_eq (p : Wires h) : read x (gate b.T (zero 0) p) = r.T (read x p) := by
  rw [read_gate,read_zero]
  obtain ⟨i,hi⟩ := (unpack_bijective h).2 (read x p)
  rw [← hi]; exact funext (hb.sq' i)

theorem B_eq (p : Wires d) (q : Wires e) : read x (gate b.B p q) = A.B (read x p) (read x q) := by
  rw [read_gate]
  obtain ⟨i,hi⟩ := (unpack_bijective d).2 (read x p)
  obtain ⟨j,hj⟩ := (unpack_bijective e).2 (read x q)
  rw [← hi,← hj]; exact funext (hb.ac i j)

theorem C_eq (p : Wires d) (q : Wires h) : read x (gate b.C p q) = r.C (read x p) (read x q) := by
  rw [read_gate]
  obtain ⟨i,hi⟩ := (unpack_bijective d).2 (read x p)
  obtain ⟨j,hj⟩ := (unpack_bijective h).2 (read x q)
  rw [← hi,← hj]; exact funext (hb.ac' i j)

theorem low_eq (p q : Word d e) :
    read x (b.lower p q) = projected r (b.term r) (word A.s x p) (word A.s x q) :=
  read_out A.s x b.z p q

theorem high_eq (p q : Word d e) :
    read x (b.upper p q) = carrierFibre (b.term r (word A.s x p) (word A.s x q)) :=
  read_out A.s x b.u p q

theorem sum_eq (p q s t : Word d e) :
    read x (b.upperSum p q s t) = carrierFibre (b.term r (word A.s x p) (word A.s x q)
      + b.term r (word A.s x s) (word A.s x t)) := by
  rw [upperSum,read_plus,read_plus,hb.T_eq,read_prod,hb.low_eq,hb.low_eq,hb.high_eq,hb.high_eq,
    carrierFibre_add]
  rfl

end Valid
end Spec
end Gruppen2048.Binary.Fourth.Layer.ANF
