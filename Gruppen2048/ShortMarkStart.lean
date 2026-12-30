module
public import Gruppen2048.ShortMarkCalc
public import Gruppen2048.ShortMarkProduct
public import Gruppen2048.ShortMarkBeta0
public import Gruppen2048.ShortMarkBeta1

/-! Vollständige Ausgangskette für die Wirkungsbahnen. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC ShortNextForms State Descent
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q : Type} [Group Q] {s : Bool} {π : Q →* TopV} {xs : List Q} {rs : Code} {m : ℕ → ℕ → ℕ}

def bl : (s : Bool) → BL s
  | false => bl0
  | true => bl1
theorem bl_prim (s : Bool) : Prim (bl s) := by cases s; exact bl0_prim; exact bl1_prim
theorem bl_all (s : Bool) : cl ((bl s).map Prod.fst) = FixLine s := by
  cases s; exact bl0_all; exact bl1_all

abbrev Raw := List (List ℕ × ℕ)
def Initial (xs : List Q) (l : Raw) : Prop :=
  ∃ gs : List ((Q ≃* Q) × ℕ), List.Forall₂ (fun t g => Full.Im xs t.1 g.1 ∧ t.2 = g.2) l gs ∧
    Prim gs ∧ cl (gs.map Prod.fst) = ⊤

def beginMoves (s : Bool) (r : ℕ) (l : Raw) : List (Move s × ℕ) :=
  (l.map fun t => ((t.1,baseXY s),t.2)) ++ ((bl s).map fun t => ((Full.idE r,pic t.1.symm),t.2))

theorem append_rel {A B : Type} {r : A → B → Prop} {l l' : List A} {u u' : List B}
    (h : List.Forall₂ r l u) (k : List.Forall₂ r l' u') : List.Forall₂ r (l++l') (u++u') := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a ih

theorem start (s : Bool) (hm : Full.Rule rs xs m)
    (hp : PC.Presents rs xs) (hπ : xs.map π = dirs) (h1 : series Q 1 = lastGens xs 3)
    {l : Raw} (hl : Initial xs l) :
    ∃ gs, Reps (engine s hm hp hπ h1) (beginMoves s rs.length l) gs ∧ Prim gs ∧
      ∀ g, g ∈ cl (gs.map Prod.fst) ↔ g.2 (zV s) = zV s := by
  obtain ⟨ds,hd,hp',ht⟩ := hl
  refine ⟨joinP ds (bl s),?_,prim_join _ (bl_prim s) _ hp',?_⟩
  · rw [Reps,beginMoves,joinP,mapP,mapP]
    apply append_rel
    · rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
      exact hd.imp fun _ _ h => ⟨⟨h.1,rfl,rfl⟩,h.2⟩
    · rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
      have he (t : AddAut (V s) × ℕ) (ht : t ∈ bl s) : t.1 (zV s) = zV s := by
        have h : t.1 ∈ cl ((bl s).map Prod.fst) := Subgroup.subset_closure (List.mem_map_of_mem ht)
        rw [bl_all] at h
        exact h
      generalize bl s = bs at he ⊢
      induction bs with
      | nil => exact .nil
      | cons t ts ih =>
        exact .cons ⟨⟨Full.Im.id hp,he t (by simp),rfl⟩,rfl⟩ (ih fun u hu => he u (by simp [hu]))
  · intro g
    rw [join_mem,ht,bl_all,and_iff_right (Subgroup.mem_top _)]
    rfl

#print axioms start
end Gruppen2048.Fifth.ShortMark
