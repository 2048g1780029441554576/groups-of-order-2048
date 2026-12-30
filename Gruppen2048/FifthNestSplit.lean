module

public import Gruppen2048.FifthNestList

/-! Aufteilung der Prüfung eines Markenbaums: jeder oberste Baum für sich, und jeder Knoten getrennt von seinen Kindern. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.State

open Descent Sym

theorem oks_nil {n a d : ℕ} {es : List (List Vec × ℕ)} {D : Sect} : ([] : List Tree).all (Tree.ok n a d es D) = true := rfl

/-- Alle Bäume einzeln geprüft. -/
theorem oks_cons {n a d : ℕ} {es : List (List Vec × ℕ)} {D : Sect} {t : Tree} {l : List Tree} (h : t.ok n a d es D = true)
    (hl : l.all (Tree.ok n a d es D) = true) : (t::l).all (Tree.ok n a d es D) = true := by
  rw [List.all_cons,h,hl]; rfl

/-- Knoten ohne seine Kinder; s ist die Kette des Stabilisators als feste Liste. -/
def nodeOk (n a : ℕ) (es : List (List Vec × ℕ)) (D : Sect) (y : ℕ) (cs : List (Option (List ℕ))) (O : List ℕ) (K : Sect) (l : List Tree) (c : ℕ)
    (s : List (List Vec × ℕ)) : Bool :=
  match run mulT (actT D) y es cs with
  | none => false
  | some (O',s') => decide (s' = s) && (Nat.blt y (2^D.k) && (State.same O' O && (subOk n a K && (Nat.ble D.k K.k && (K.mb.map (· % 2^D.k) == D.mb &&
      (s.all (fun x => keepsOk K x.1) && (overOk D.k y K.k (l.map fun t => (t.y,t.O,t.c)) && Nat.beq (l.map Tree.c).sum c)))))))

/-- Ein Knoten aus seiner eigenen Prüfung und den geprüften Kindern. -/
theorem node_ok {n a d : ℕ} {es : List (List Vec × ℕ)} {D : Sect} {y : ℕ} {cs : List (Option (List ℕ))} {O : List ℕ} {K : Sect} {l : List Tree} {c : ℕ}
    (s : List (List Vec × ℕ)) (h : nodeOk n a es D y cs O K l c s = true) (hl : l.all (Tree.ok n a d s K) = true) :
    Tree.ok n a (d+1) es D (.node y cs O K l c) = true := by
  unfold nodeOk at h
  simp only [Tree.ok]
  split at h
  · cases h
  · rename_i O' s' hq
    rw [hq]
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    obtain ⟨rfl,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,hl⟩

end Gruppen2048.Fifth.State
