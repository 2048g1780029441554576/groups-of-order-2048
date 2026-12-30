module

public import Gruppen2048.PcMarkThree

/-!
# Die 168 geordneten Basen von 𝔽₂³

Jeder Eintrag des Protokolls verweist auf eine bereits erreichte Basis und
auf einen der zwei elementaren Schritte. Der Test auf trivialen Kern
weist nach, dass keine weitere Basis benötigt wird.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

def replayWords (rs : Code) (gs : Moves) : Moves → List (ℕ × ℕ) → Moves
  | ms, [] => ms
  | ms, (i,j)::cs =>
    match ms[i]?, gs[j]? with
    | some a, some b => replayWords rs gs (compose rs a b :: ms) cs
    | _,_ => []

theorem replayWords_reach {G : Type} [Group G] {xs : List G} {rs : Code}
    (hp : Presents rs xs) (gs : Moves) (cs : List (ℕ × ℕ)) (ms : Moves)
    (h : ∀ a ∈ ms, Reach gs xs (substW xs a)) :
    ∀ a ∈ replayWords rs gs ms cs, Reach gs xs (substW xs a) := by
  induction cs generalizing ms with
  | nil => exact h
  | cons c cs ih =>
    obtain ⟨i,j⟩ := c
    rw [replayWords]
    split
    · rename_i u v hu hv
      apply ih
      rw [List.forall_mem_cons]
      refine ⟨?_,h⟩
      rw [← substW_comp hp.rels]
      exact (h u (List.mem_of_getElem? hu)).trans (.single (List.mem_of_getElem? hv))
    · simp

def gl3trace : List (ℕ × ℕ) := [
  (0,0),(1,1),(1,0),(2,1),(2,0),(2,1),(2,0),(2,0),(3,1),(3,0),(3,0),(4,1),
  (4,1),(4,0),(4,0),(5,1),(5,1),(5,0),(5,0),(5,0),(6,1),(6,1),(6,0),(6,0),
  (6,0),(7,1),(7,0),(8,1),(8,1),(8,0),(8,0),(8,0),(9,1),(9,0),(10,1),(10,1),
  (10,0),(10,1),(10,0),(10,0),(10,0),(11,1),(11,0),(12,1),(12,1),(12,0),(12,1),(12,0),
  (12,0),(12,0),(13,1),(13,0),(13,0),(14,1),(14,0),(15,1),(15,1),(15,0),(14,0),(14,0),
  (14,0),(15,1),(15,0),(15,0),(16,1),(16,0),(17,1),(17,1),(16,1),(16,1),(16,0),(16,1),
  (16,0),(16,0),(16,0),(16,0),(17,1),(17,0),(18,1),(18,1),(17,1),(17,1),(17,0),(17,1),
  (17,0),(17,0),(17,0),(16,0),(17,1),(17,0),(17,1),(17,0),(18,1),(18,1),(18,1),(18,0),
  (18,1),(18,0),(18,0),(18,0),(17,0),(18,1),(18,0),(18,1),(18,0),(19,1),(19,0),(20,1),
  (20,1),(19,1),(19,0),(19,1),(19,0),(19,0),(18,0),(19,1),(19,0),(19,1),(19,0),(20,1),
  (20,0),(21,1),(21,1),(20,1),(20,0),(20,1),(20,0),(20,1),(20,0),(20,0),(20,0),(20,0),
  (21,1),(21,0),(21,1),(21,0),(22,1),(22,1),(21,1),(21,0),(21,1),(21,0),(21,1),(21,0),
  (21,0),(21,0),(21,0),(22,1),(22,0),(22,1),(21,0),(22,1),(22,0),(22,0),(23,1),(21,1),
  (21,0),(21,1),(21,0),(20,0),(20,1),(20,0),(18,0),(17,0),(18,1),(11,1),(6,0)]

def gl3 : Moves := replayWords elem3 gen3 [ident 3] gl3trace

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem gl3_size : gl3.length = 168 := by decide +kernel

theorem gl3_complete : valid3 gl3 = true := by decide +kernel

theorem marked3 : Marked [3] elem3 gen3 := by
  apply mark3_of_moves gl3_complete
  intro G _ xs hp
  apply replayWords_reach hp
  intro a ha
  rw [List.mem_singleton.mp ha, show 3 = elem3.length from rfl, substW_ident hp.rels]
  exact .refl

end Gruppen2048.PC.Mark
