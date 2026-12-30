module

public import Gruppen2048.LayerJoin

/-! Wiederholt vorkommende vollständige Zahlenblöcke werden nur
einmal geprüft. Die entfaltete Liste enthält alle Wiederholungen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Eval

abbrev Packet := ℕ × Block

def expand (ps : List Packet) := ps.flatMap fun p => List.replicate p.1 p.2

def packetCheck (ps : List Packet) := ps.all fun p => p.2.check

def packetTotal (ps : List Packet) := (ps.map fun p => p.1 * p.2.term).sum

theorem repeated (u : Block) (n : ℕ) (hu : u.check = true) :
    checked (List.replicate n u) = true ∧ total (List.replicate n u) = n * u.term := by
  induction n with
  | zero => simp [checked,total]
  | succ n ih =>
    rw [List.replicate_succ,Nat.succ_mul,add_comm]
    exact ⟨Bool.and_eq_true_iff.mpr ⟨hu,ih.1⟩,congrArg (u.term + ·) ih.2⟩

theorem packets_ok {ps : List Packet} {n : ℕ}
    (h : packetCheck ps = true ∧ packetTotal ps = n) :
    checked (expand ps) = true ∧ total (expand ps) = n := by
  obtain ⟨hc,rfl⟩ := h
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rw [packetCheck,List.all_cons,Bool.and_eq_true] at hc
    exact join_checked (repeated p.2 p.1 hc.1) (ih hc.2)

#print axioms packets_ok

end Gruppen2048.Binary.Fourth.Layer.Eval
