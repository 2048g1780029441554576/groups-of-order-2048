module

public import Gruppen2048.LayerRootPacket

/-! Compute the weight and verify consecutive orbit labels within one batch. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Wide Third.Support Orb

variable {d e h k n : ℕ} {s : Family d e} {cs : List (List ℕ)} {M : List PQ}
  {l : Rays} {m : Masks e d} {ts : Fin n → Sample} {q : Vec d → Vec e}

def weigh (h : ℕ) (M : List PQ) (l : Rays) : List Item → ℕ
  | [] => 0
  | x :: xs => (tags h M l x.w).length + weigh h M l xs

def addresses (h : ℕ) (M : List PQ) (l : Rays) (f : ℕ → ℕ) : ℕ → List Item → Bool
  | _, [] => true
  | i, x :: xs => Nat.beq (f (largest (tags h M l x.w))) i && addresses h M l f (i+1) xs

theorem tally (ctx : Context s cs M m ts q) (l : Rays) (h k : ℕ)
    (xs : List Item) (hx : (xs.all fun x => x.check n h k cs M m l) = true)
    (f : ℕ → ℕ) (i : ℕ) (ha : addresses h M l f i xs = true) :
    Packet s l f i (i+xs.length) (weigh h M l xs) (batch ctx l h k xs hx).a := by
  induction xs generalizing i with
  | nil => exact Packet.zero s l f i
  | cons x xs ih =>
    have hv := (Bool.and_eq_true_iff.mp hx).1
    have hw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp hv).1).1).1
    have hl := Bool.and_eq_true_iff.mp ha
    have hh : Packet s l f i (i+1) (tags h M l x.w).length
        (piece ctx (h := h) (k := k) (l := l) x hv).a :=
      Packet.one ctx.moves (A := x.w.dat ctx.cross hw) rfl (x.w.dat_fits ctx.cross hw)
        (piece ctx (h := h) (k := k) (l := l) x hv).checked (Nat.beq_eq.mp hl.1)
    rw [List.length_cons,show i + (xs.length + 1) = i + 1 + xs.length by omega]
    exact hh.join (ih (Bool.and_eq_true_iff.mp hx).2 (i+1) hl.2)

#print axioms tally

end Gruppen2048.Binary.Fourth.Layer.Root
