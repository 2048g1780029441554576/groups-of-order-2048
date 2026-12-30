module

public import Gruppen2048.CubicWideProjection

/-! The seven planes are the quotients of the universal action by its
seven lines. We use kernels to test stability, without orbit weights. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Two

open Pairing Three

set_option maxHeartbeats 350000
set_option maxRecDepth 8192

variable {d : ℕ} {s : Family d 2} (R : Shared s)

def cutAct (i : Fin 7) : ActionData d 2 2 where
  toFun x := (cut i).comp (Three.action R x)
  map_add' x y := by rw [map_add,LinearMap.comp_add]
  map_smul' k x := by rw [map_smul,LinearMap.comp_smul]; rfl

def pick (i : Fin 7) : SolvePairs s 2 := by
  refine ⟨⟨(cut i).comp square,cutAct R i⟩,?_,?_⟩
  · intro x y
    have hh := congrArg (cut i) (compatible R x y)
    rw [map_add (cut i),map_add (cut i),map_zero] at hh
    exact hh
  · rw [full_iff_solve,injective_iff_map_eq_zero]
    intro f he
    have hs : f.comp (cut i) = 0 := by
      apply solve_values_ext (full R)
      · intro w
        exact congrFun (LinearMap.congr_fun (congrArg Prod.fst he) w) 0
      · intro x w
        exact congrFun (LinearMap.congr_fun (LinearMap.congr_fun (congrArg Prod.snd he) x) w) 0
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := cut_onto i w
    exact LinearMap.congr_fun hs v

noncomputable def plane (i : Fin 7) : Planes s 2 :=
  ⟨solveRange (pick R i),solveRange_finrank _⟩

theorem plane_inj : Function.Injective (plane R) := by
  intro i j h
  obtain ⟨Z,hS,hB⟩ := (solveRange_eq_iff (pick R i) (pick R j)).mp (congrArg Subtype.val h)
  have he : Z.toLinearMap.comp (cut i) = cut j := solve_values_ext (full R) hS hB
  apply cut_unique
  rw [← he,LinearMap.comp_apply,cut_zero,map_zero]

theorem plane_all (hd : Module.finrank F (solveSpace s) = 3) : Function.Bijective (plane R) := by
  let := Fintype.ofFinite (Planes s 2)
  rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin,← Nat.card_eq_fintype_card,
    planes_card _ _ (by rw [hd]; decide),hd]
  exact ⟨plane_inj R,by decide +kernel⟩

noncomputable def slice (i : Fin 7) := ofPair (pick R i)

theorem seven (hd : Module.finrank F (solveSpace s) = 3) (P : parent s) :
    parentScore 2 P = ∑ i, score (slice R i) P.val := by
  let := Fintype.ofFinite (Planes s 2)
  rw [parentScore,← Equiv.sum_comp (Equiv.ofBijective _ (plane_all R hd))]
  exact Finset.sum_congr rfl fun i _ => score_pair (plane R i) (pick R i) rfl _

#print axioms seven

end Gruppen2048.Binary.Third.Wide.Two
