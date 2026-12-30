module

public import Gruppen2048.LayerSwitchFixed
public import Gruppen2048.LayerSwitchBundle
public import Gruppen2048.LayerSwitchScaled
public import Gruppen2048.LayerRootRowSwitchInvariant

/-! Die tatsächliche gemeinsame Lösungsmenge. Jede stabile Ebene
trägt die untere Gleichung, die Scherparameter und den Quotienten
der höchsten Schicht. Leere Fasern tragen die leere Menge. -/
@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch.Direct

open Third Third.Pairing Third.Wide Start
open scoped Classical
attribute [local instance] Start.lowerGroup Start.restGroup
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1400000

variable {d e h : ℕ} {A : Datum d e h} {r : Next A 1}

structure Change (o : Start r) (P : Sym r) where
  y : Lower r → Lower r
  z : Lower r → Pair d → Vec 1
  b : Lower r → Params d e h 1 → Pair d → Vec 1
  step : ∀ x, ∃ t, Step (o.raw (x,t)).val
    (o.raw (y x,z x + topLinear P.val (onTop_exists P).choose t)).val P.val
  move : ∀ x p, lowerMap r p = y x - x → o.Rebase (y x) x p (b x p - z x)

theorem exists_change (o : Start r) (P : Sym r) : Nonempty (Change o P) := by
  have act (x : Lower r) : ∃ y z, P • o.classOf (x,0) = o.classOf (y,z) := by
    obtain ⟨⟨y,z⟩,he⟩ := o.class_onto (P • o.classOf (x,0))
    exact ⟨y,z,he.symm⟩
  choose y z hy using act
  have adjust (x : Lower r) (p : Params d e h 1) :
      ∃ b, lowerMap r p = y x - x → o.Rebase (y x) x p (b-z x) := by
    by_cases hh : lowerMap r p = y x - x
    · obtain ⟨v,hv⟩ := Rebase.exists_of_move o hh
      exact ⟨v+z x,fun _ => by rwa [add_sub_cancel_right]⟩
    exact ⟨0,fun h => (hh h).elim⟩
  choose b hb using adjust
  refine ⟨y,z,b,fun x => ⟨0,?_⟩,hb⟩
  rw [map_zero,add_zero]
  exact (smul_iff P _ _).mp (hy x)

variable {o : Start r} {P : Sym r}

abbrev RootSet (q : Change o P) :=
  Vec (Module.finrank F (Output P)) ×
    {v : Lower r × Params d e h 1 // goodPair (removed P).mkQ v.1 (q.y v.1) (q.b v.1) v.2}

theorem root_count (q : Change o P) :
    Nat.card (RootSet q) = Nat.card (Params d e h 1) * Nat.card (MulAction.fixedBy (Points r) P) := by
  let := Fintype.ofFinite (Lower r)
  have he := o.fixed_word P (onTop_exists P).choose_spec (removed P).mkQ (removed P).mkQ_surjective
    (Submodule.ker_mkQ _) q.y q.z q.b q.step q.move
  rw [RootSet,Nat.card_prod,Nat.card_eq_fintype_card (α := Vec _),vec_card]
  exact he.symm

noncomputable def solutions (a : Frame d e h 1) (S : First d) : Type :=
  if hp : S ∈ stab a then
    if ho : Nonempty (Start a.2) then
      RootSet (Classical.choice (exists_change (Classical.choice ho) (⟨S,hp⟩ : Sym a.2)))
    else Empty
  else Empty

instance finiteSolutions (a : Frame d e h 1) (S : First d) : Finite (solutions a S) := by
  have : Finite (Params d e h 1) := Module.finite_of_finite F
  unfold solutions
  split
  · split <;> infer_instance
  · infer_instance

theorem solution_count (a : Frame d e h 1) (S : First d) :
    Nat.card (solutions a S) = Nat.card (Params d e h 1) * Tall.counts a S := by
  by_cases hp : S ∈ stab a
  · rw [solutions,dif_pos hp,Tall.counts,dif_pos hp]
    by_cases ho : Nonempty (Start a.2)
    · rw [dif_pos ho]
      exact root_count _
    rw [dif_neg ho]
    have : IsEmpty (Fibre a) := not_nonempty_iff.mp (mt (fibre_nonempty a.2).mp ho)
    simp
  · simp [solutions,Tall.counts,hp]

variable {s : Family d e}

abbrev FamilySet (m : Mark s) (h : ℕ) (S : First d) :=
  Σ U : Rooms m h, solutions (m.frame U) S

abbrev All (m : Mark s) (h : ℕ) := Σ S : Mark.H m, FamilySet m h S.val

theorem family_count (m : Mark s) (h : ℕ) (S : First d) :
    Nat.card (FamilySet m h S) =
      Nat.card (Params d e h 1) * Root3431.Fold.Motion.amount m h S := by
  let := Fintype.ofFinite (Rooms m h)
  rw [FamilySet,Nat.card_sigma,Root3431.Fold.Motion.amount,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => solution_count _ _

theorem all_count (m : Mark s) (h : ℕ) :
    Nat.card (All m h) = Nat.card (Params d e h 1) * m.points h := by
  let := Fintype.ofFinite (Mark.H m)
  rw [All,Nat.card_sigma,Mark.points,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => family_count _ _ _

theorem parameter_count : Nat.card (Params 4 4 2 1) = 2^26 := by
  have hc (i j : ℕ) : Nat.card (Vec i →ₗ[F] Vec j) = 2^(i*j) := by
    rw [Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod,Module.finrank_linearMap,
      Module.finrank_fin_fun,Module.finrank_fin_fun]
  rw [Params,Nat.card_prod,Nat.card_prod,hc,hc,hc]
  decide +kernel

#print axioms exists_change
#print axioms root_count
#print axioms solution_count
#print axioms family_count
#print axioms all_count
#print axioms parameter_count
end Gruppen2048.Binary.Fourth.Layer.Switch.Direct
