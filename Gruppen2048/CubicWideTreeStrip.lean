module

public import Gruppen2048.CubicWideTreeCheck

/-! Discard the witnesses after verifying a level. The next level only
needs the entries, so its checks can run independently. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment.Tree

def Bank.strip : Bank → Bank
  | .point a _ _ => .point a [] []
  | .join k l r => .join k l.strip r.strip

theorem Bank.read_strip (b : Bank) (i : ℕ) : b.strip.read i = b.read i := by
  induction b generalizing i with
  | point => rfl
  | join k l r ihl ihr => simp only [strip,read,ihl,ihr]

theorem Verified.strip {d h e sg n : ℕ} {b : Bank} (hb : Verified d h e sg n b) :
    Verified d h e sg n b.strip := by
  intro i
  rw [Bank.read_strip]
  exact hb i

def emptyBank : Bank := .point ⟨[],[]⟩ [] []

end Gruppen2048.Binary.Third.Moment.Tree
