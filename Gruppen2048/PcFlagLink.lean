module

public import Gruppen2048.Pc422BaseFlagClosing

/-! Rückführung eines Stabilisatorproblems mit zwei veränderten Markierungen.
Der Parameter rev hält die Richtung fest, in der der Schlussweg benötigt wird. -/

@[expose] public section

namespace Gruppen2048.PC.Mark.Flag

def Exhausts {G H : Type} [Group G] [Group H] (rs : Code) (φ : G →* H) (vs : List ℕ)
    (n : ℕ) : Prop :=
  ∀ {xs : List H}, Presents rs xs → ∀ ps : List ℕ, ps.Nodup → ps.length = n →
    (∀ a ∈ ps, a ∈ vs ∧ HasLine φ rs xs a) → Exact rs φ xs vs ps

def Shift (rs : Code) (vs ps : List ℕ) (g : Images) (qs : List ℕ) : Prop :=
  Preserves rs g ∧ qs.Nodup ∧ qs.length = ps.length ∧
    ∀ q ∈ qs, q ∈ vs ∧ ∃ p ∈ ps, p ∈ vs ∧ Sends rs g p q

def Link (rs : Code) (vs ps : List ℕ) (f g : Images) (hs ls : Moves) (rev : Bool) : Prop :=
  ∀ {G H : Type} [Group G] [Group H] {φ : G →* H} {xs ys : List H},
    Presents rs xs → Presents rs ys → Exhausts rs φ vs ps.length →
    Exact rs φ xs vs ps → Exact rs φ ys vs ps →
    Reach hs (substW xs f) (substW ys g) →
    if rev then Reach ls ys xs else Reach ls xs ys

end Gruppen2048.PC.Mark.Flag
