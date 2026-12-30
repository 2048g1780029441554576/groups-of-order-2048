module

public import Gruppen2048.Pc2231BaseTools

/-!
# Verkettung geprüfter Verzweigungsblöcke

Lange Listen von Eltern- und Kindercodes werden in kurzen Abschnitten geprüft.
Die Zerlegung der Kinderliste nach Eltern bleibt dabei hinter einer
Existenzaussage verborgen, sodass keine Liste von Listen auftritt.
-/

@[expose] public section

namespace Gruppen2048.PC.TwoTwoThree

/-- Die Codes `ss` sind die aneinandergehängten Kinder der Elterncodes `rs`. -/
def PieceRun (p : List ℕ) (k : ℕ) (rs ss : List Code) : Prop :=
  ∃ xss : List (List Code), List.Forall₂ (Piece p k) rs xss ∧ xss.flatten = ss

variable {p : List ℕ} {k : ℕ} {t : Code → ℕ → Bool} {r : Code}
  {xs rs ss as bs cs ds : List Code}

/-- Ohne Eltern gibt es keine Kinder. -/
theorem PieceRun.nil : PieceRun p k [] [] :=
  ⟨[],List.Forall₂.nil,by simp⟩

/-- Ein geprüfter Elterncode wird vorne angefügt. -/
theorem PieceRun.cons (hp : Piece p k r xs) (hs : PieceRun p k rs ss) :
    PieceRun p k (r :: rs) (xs ++ ss) := by
  obtain ⟨xss,h,rfl⟩ := hs
  exact ⟨xs :: xss,List.Forall₂.cons hp h,by simp⟩

/-- Zwei geprüfte Abschnitte lassen sich hintereinanderhängen. -/
theorem PieceRun.append (ha : PieceRun p k as bs) (hc : PieceRun p k cs ds) :
    PieceRun p k (as ++ cs) (bs ++ ds) := by
  obtain ⟨xss,h,rfl⟩ := ha
  induction h with
  | nil => simpa using hc
  | cons hp _ ih =>
    simpa only [List.flatten_cons,List.cons_append,List.append_assoc] using
      PieceRun.cons hp ih

/-- Ein Abschnitt über alle Eltern einer Stufe liefert die vollständige nächste
Stufe, und deren Codes sind paarweise nicht isomorph. -/
theorem PieceRun.total (hs : PieceRun p k rs ss) (h : Stage p t rs)
    (ha : rs.Pairwise Apart) :
    Stage (p ++ [k]) (growsLayer p.sum k) ss ∧ ss.Pairwise Apart := by
  obtain ⟨xss,hx,rfl⟩ := hs
  exact gather h ha hx

end Gruppen2048.PC.TwoTwoThree
