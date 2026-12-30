module

public import Gruppen2048.PcSpaceCount
public import Gruppen2048.Bits

/-!
# Weglassen der ersten Koordinate

Die Projektion, die die Koordinate 0 vergisst, ist surjektiv und besitzt
einen eindimensionalen Kern. Dieser besteht genau aus dem Nullvektor und dem
ersten Einheitsvektor. Ein Unterraum ist daher genau dann disjunkt zum Kern,
wenn er den ersten Einheitsvektor nicht enthält. In der Bitdarstellung
entspricht die Projektion einer Verschiebung um eine Stelle nach rechts.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Die lineare Abbildung, die die Koordinate 0 weglässt. -/
def dropFirst (e : ℕ) : Vec (e+1) →ₗ[F] Vec e where
  toFun v := fun i => v i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem dropFirst_apply (e : ℕ) (v : Vec (e+1)) (i : Fin e) :
    dropFirst e v i = v i.succ := rfl

/-- Der erste Einheitsvektor hat an der Stelle 0 den Wert 1. -/
theorem unit_first_zero (e : ℕ) : (unit 0 : Vec (e+1)) 0 = 1 := by
  change (if (0 : Fin (e+1)) = 0 then (1 : F) else 0) = 1
  exact if_pos rfl

/-- Der erste Einheitsvektor verschwindet an allen weiteren Stellen. -/
theorem unit_first_succ {e : ℕ} (i : Fin e) : (unit 0 : Vec (e+1)) i.succ = 0 := by
  change (if (0 : Fin (e+1)) = i.succ then (1 : F) else 0) = 0
  exact if_neg (Ne.symm (Fin.succ_ne_zero i))

theorem dropFirst_surjective (e : ℕ) : Function.Surjective (dropFirst e) := by
  intro w
  -- Als Urbild dient w mit vorangestellter Null.
  refine ⟨fun i => Fin.cases (motive := fun _ => F) 0 w i, ?_⟩
  funext i
  change Fin.cases (motive := fun _ => F) 0 w i.succ = w i
  first
    | rfl
    | simp

theorem dropFirst_rank (e : ℕ) : rankOf (dropFirst e).ker = 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (dropFirst e)
  have hd (n : ℕ) : Module.finrank F (Vec n) = n := by
    first
      | exact Module.finrank_fin_fun F
      | simp
  rw [LinearMap.range_eq_top.mpr (dropFirst_surjective e), finrank_top, hd, hd] at h
  exact Nat.add_left_cancel h

theorem dropFirst_ker {e : ℕ} (x : Vec (e+1)) :
    x ∈ (dropFirst e).ker ↔ x = 0 ∨ x = unit 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have hs (i : Fin e) : x i.succ = 0 := congrFun h i
    -- Über dem Zweierkörper gibt es für die Koordinate 0 nur zwei Werte.
    have hb (a : F) : a = 0 ∨ a = 1 := by
      have hz : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      exact hz a
    rcases hb (x 0) with h0 | h0
    · left
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h0
      · exact hs j
    · right
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h0.trans (unit_first_zero e).symm
      · exact (hs j).trans (unit_first_succ j).symm
  · rintro (rfl | rfl)
    · exact map_zero _
    · funext i
      exact unit_first_succ i

theorem dropFirst_disjoint {e : ℕ} (U : Plane (e+1)) :
    Disjoint (dropFirst e).ker U ↔ (unit 0 : Vec (e+1)) ∉ U := by
  rw [Submodule.disjoint_def]
  constructor
  · intro h hu
    have h0 : (unit 0 : Vec (e+1)) = 0 :=
      h _ ((dropFirst_ker _).mpr (Or.inr rfl)) hu
    have h1 : (unit 0 : Vec (e+1)) 0 = 0 := congrFun h0 0
    rw [unit_first_zero] at h1
    exact (one_ne_zero : (1 : F) ≠ 0) h1
  · intro hn x hx hu
    rcases (dropFirst_ker x).mp hx with h | h
    · exact h
    · rw [h] at hu
      exact (hn hu).elim

/-- In der Bitdarstellung ist das Weglassen der Koordinate 0 eine
Verschiebung um eine Stelle nach rechts. -/
theorem dropFirst_unpack (e x : ℕ) :
    dropFirst e (unpack (e+1) x) = unpack e (x >>> 1) := by
  funext i
  have h : (x >>> 1).testBit i.val = x.testBit i.succ.val := by
    rw [Nat.testBit_shiftRight, Fin.val_succ, Nat.add_comm 1 i.val]
  change (if x.testBit i.succ.val then (1 : F) else 0) =
    if (x >>> 1).testBit i.val then (1 : F) else 0
  rw [h]

end Gruppen2048.Binary.Space
