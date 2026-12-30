module

public import Gruppen2048.FifthNest

/-! Tafelnachweise für Listen von Markenbäumen. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.State

theorem trees_nil {d : ℕ} : ∀ t ∈ ([] : List Tree), Tree.St d t := by simp

theorem trees_cons {d : ℕ} {t : Tree} {l : List Tree} (h : Tree.St d t) (hl : ∀ t ∈ l, Tree.St d t) : ∀ t' ∈ t::l, Tree.St d t' :=
  List.forall_mem_cons.mpr ⟨h,hl⟩

end Gruppen2048.Fifth.State
