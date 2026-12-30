module

public import Gruppen2048.PcGrowMask
public import Gruppen2048.PcFastInterface

/-! Maskenwege ohne Angabe der Zwischenbasen. -/

@[expose] public section

namespace Gruppen2048.PC.Journey

abbrev Action := ℕ → Option ℕ
abbrev Ticket := ℕ × List ℕ

def Verified (a : Action) (xs : List (ℕ × ℕ)) : Prop :=
  ∀ x y, a x = some y → (x,y) ∈ xs

def Acts (fs : List Action) (as : Mark.LineTable) : Prop :=
  ∀ f ∈ fs, ∃ a ∈ as, Verified f a

def ride (fs : List Action) (ls : List ℕ) : List ℕ → List ℕ
  | [] => ls
  | i :: is => match fs[i]? with
    | none => ls
    | some f => ride fs (ls.filterMap f) is

def covers (z : BasisTree) (fs : List Action) (bs : List ℕ) (u : Ticket) : Bool :=
  let ls := ride fs (combos bs).tail u.2
  (combos (z.pick u.1)).tail.all (ls.contains ·)

def check (z : BasisTree) (fs : List Action) : List (List ℕ) → List Ticket → Bool
  | [], [] => true
  | b::bs, u::us => covers z fs b u && check z fs bs us
  | _, _ => false

end Gruppen2048.PC.Journey
