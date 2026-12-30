module

public import Gruppen2048.CubicPlaneSparse
public import Gruppen2048.CubicRouteWalk

/-! Eine zertifizierte Liste über die erste Linearform. Jede Zeile
enthält den Wert einer geprüften Beispielrechnung und eine Folge
kommutierender Basiswechsel von dort zur gewünschten Linearform. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

open Pairing Pairing.Route

abbrev Seed := ℕ × ℕ
abbrev Step := ℕ × Seed × Route.Path

variable {d m : ℕ} {P : First d} {ps : Places} {xs gs : List ℕ}
    {moves : List Move} {tab : List Seed} {rs : List Step}

def tally (rs : List Step) := (rs.map fun r => r.2.1.2).sum

def tabOK (d m : ℕ) (ps : Places) (gs : List ℕ) (tab : List Seed) : Prop :=
  ∀ a ∈ tab, a.1 < 2^d ∧ fastRow d m ps gs a.1 = a.2

theorem tabOK_cons {a : Seed} :
    tabOK d m ps gs (a :: tab) ↔
      (a.1 < 2^d ∧ fastRow d m ps gs a.1 = a.2) ∧ tabOK d m ps gs tab := by
  simp only [tabOK,List.forall_mem_cons]

theorem tabOK_nil : tabOK d m ps gs [] := by
  intro a ha
  contradiction

def goodStep (moves : List Move) (tab : List Seed) (r : Step) :=
  tab.contains r.2.1 && r.2.2.all (fun j => decide (j < moves.length)) &&
    (walk moves r.2.2 r.2.1.1 == r.1)

theorem fastRow_sum (hx : Encodes P xs) (hm : moves.all (goodMove d xs) = true)
    (ht : tabOK d m ps gs tab) (hr : rs.all (goodStep moves tab) = true)
    (he : rs.map Prod.fst = List.range (2^d))
    (hmove : ∀ Q : First d, P * Q = Q * P → ∀ l : Covec d,
       fastRow d m ps gs (covecCode l) = fastRow d m ps gs (covecCode (pullForm Q l))) :
    sparse d m ps gs = tally rs := by
  rw [sparse,← he,List.map_map,tally]
  apply congrArg List.sum
  refine List.map_congr_left ?_
  intro r h
  have hc := List.all_eq_true.mp hr r h
  rw [goodStep,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hc
  obtain ⟨⟨ha,hj⟩,hw⟩ := hc
  obtain ⟨hb,hf⟩ := ht _ ha
  obtain ⟨Q,hQ,hq⟩ := walk_ok hx hm hj
  let l := (covecEquiv d).symm ⟨r.2.1.1,hb⟩
  have hl : covecCode l = r.2.1.1 := covecEquiv_symm_code _
  have ht' := hq l
  rw [hl,hw] at ht'
  change fastRow d m ps gs r.1 = r.2.1.2
  rw [ht',← hmove Q hQ l,hl,hf]

end Gruppen2048.Binary.Third.Plane
