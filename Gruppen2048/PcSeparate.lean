module

public import Gruppen2048.PcBase22Parent
public import Gruppen2048.PcEnumeration
public import Gruppen2048.PcCenter

/-!
Der Nachweis der Verschiedenheit braucht nur diejenigen Eltern zu
vergleichen, von denen Vertreter in der letzten Liste abstammen.
-/

@[expose] public section

namespace Gruppen2048.PC

def within : Code → Bool
  | [] => true
  | r :: rs => within rs && r.images.length == rs.length && decide (r.sq < 2 ^ rs.length) &&
    r.images.all (fun a => decide (a < 2 ^ rs.length))

theorem within_iff (rs : Code) : within rs = true ↔ Bounded rs := by
  induction rs with
  | nil => simp [within, Bounded]
  | cons r rs ih =>
    simp only [within, Bounded, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ih,
      List.all_eq_true, and_assoc]

instance (rs : Code) : Decidable (Bounded rs) := decidable_of_iff _ (within_iff rs)

def Apart (r s : Code) : Prop :=
  ∀ {G : Type} [Group G], HasCode G r → HasCode G s → False

def Value (f : Code → ℕ) (rs : Code) (n : ℕ) : Prop :=
  Bounded rs ∧ ∀ {G : Type} [Group G] {xs : List G}, Presents rs xs → f rs = n

variable {f : Code → ℕ} {r s : Code} {i j : ℕ}

theorem Value.apart (hi : Value f r i) (hj : Value f s j) (hf : Invariant f)
    (hne : i ≠ j) : Apart r s := by
  rintro G inst ⟨xs,hx⟩ ⟨ys,hy⟩
  exact hne ((hi.2 hx).symm.trans ((hf hx hy hi.1 hj.1 (MulEquiv.refl G)).trans (hj.2 hy)))

theorem Value.of_eq (hb : Bounded r) (h : f r = i) : Value f r i :=
  ⟨hb,fun _ => h⟩

theorem Value.central (hb : Bounded r) {k : ℕ} (hk : k ≤ r.length)
    (ht : centralTail r k = true)
    (h : 2 ^ (r.length-k) * countRange (Quick.central r) k 0 = i) :
    Value (Probe.central 0).count r i :=
  ⟨hb,fun hp => (center_short hp hb hk ht).trans h⟩

end Gruppen2048.PC
