module

public import Gruppen2048.Progress
public import Gruppen2048.FinalOpen
public import Gruppen2048.FinalMeaning

/-!
# Der Schlusssatz

`openProfiles` wird aus `pendingProfiles` berechnet und schrumpft mit jedem
Eintrag in `Progress.lean` von selbst. Ist die Liste leer, so genügt
`groups_2048_of_none (by decide +kernel)`.
-/

@[expose] public section

namespace Gruppen2048

theorem pending_sublist (c : ℕ) : (pendingProfiles c).Sublist (candidates c) := by
  unfold pendingProfiles
  split
  · exact List.nil_sublist _
  · exact List.filter_sublist.trans List.filter_sublist

theorem rows_table : rowsOf = tableFor := by
  funext c
  unfold rowsOf tableFor
  rfl

/-- Alle noch offenen Profile. -/
def openProfiles : List Shape := [2,3,4,5,6,7,8,9,10].flatMap pendingProfiles

/-- Der Sollwert eines Profils. -/
def target (p : Shape) : ℕ := predicted p (tableFor p.length)

private theorem flat_sum (f : Shape → ℕ) (l : List ℕ) :
    ((l.flatMap pendingProfiles).map f).sum =
      (l.map fun c => ((pendingProfiles c).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih]; rfl

theorem length_of_pending {c : ℕ} {p : Shape} (h : p ∈ pendingProfiles c) : p.length = c :=
  ((candidate_iff p c).mp ((pending_sublist c).subset h)).1

/-- Ohne jede Annahme: Die Gesamtzahl weicht vom Sollwert genau um die
Abweichungen der offenen Profile ab. -/
theorem groups_2048_balance :
    numberOfGroups 2048 + (openProfiles.map target).sum =
      1780029441554576 + (openProfiles.map profileCount).sum := by
  have h := balance pendingProfiles (fun c _ _ => pending_sublist c)
    (fun c _ hu p hp hn => rows_table ▸ solved_profiles hu p hp hn)
  rw [openProfiles,flat_sum,flat_sum]
  have he (c : ℕ) : (pendingProfiles c).map target =
      (pendingProfiles c).map (predicted · (rowsOf c)) :=
    List.map_congr_left fun p hp => by rw [target,length_of_pending hp,rows_table]
  simp only [he]
  exact h

/-- Die Gesamtzahl stimmt genau dann, wenn die Summe der offenen Profile stimmt. -/
theorem groups_2048_iff : numberOfGroups 2048 = 1780029441554576 ↔
    (openProfiles.map profileCount).sum = (openProfiles.map target).sum := by
  have h := groups_2048_balance
  omega

/-- Der Schlusssatz unter den noch offenen Sollwerten. -/
theorem groups_2048_of_open (h : ∀ p ∈ openProfiles, profileCount p = target p) :
    numberOfGroups 2048 = 1780029441554576 :=
  groups_2048_iff.mpr (congrArg List.sum (List.map_congr_left h))

/-- Der Schlusssatz, sobald kein Profil mehr offen ist. -/
theorem groups_2048_of_none (h : openProfiles = []) : numberOfGroups 2048 = 1780029441554576 :=
  groups_2048_of_open (by simp [h])

#print axioms groups_2048_balance
#print axioms groups_2048_of_none

end Gruppen2048
