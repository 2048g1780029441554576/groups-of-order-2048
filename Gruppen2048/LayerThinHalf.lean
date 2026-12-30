module

public import Gruppen2048.LayerProbes

/-! Independent witnesses for the two summands of the lower equations. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Probe

open Third Third.Pairing Sparse

variable {d e h k m n : ℕ} {A : Datum d e h} {r : Next A k}

def leftSide (T : Vec h →ₗ[F] Vec k) (C : ActionData d h k)
    (u : Rows d h) (x y : Vec d) :=
  let p := ev u x y + ev u y x
  T p + (C x p + C y (ev u x x))

def rightSide (rows : Rows d e) (u : (Vec e →ₗ[F] Vec k) × ActionData d e k) (x y : Vec d) :=
  let q := ev rows x y + ev rows y x
  u.1 q + (u.2 x q + u.2 y (ev rows x x))

variable {ι : Type} {ts : Fin n → Sample d k} {ws : List ℕ}

def SampleBlock (ts : Fin n → Sample d k) (fn : ι → Cochain d k) (ws : List ℕ) :=
  (∀ w ∈ ws, w < 2 ^ n) ∧ ∀ w ∈ ws, ∃ u, measure ts (fn u) = unpack n w

theorem sampleBlock (ts : Fin n → Sample d k) (fn : ι → Cochain d k) (ws : List ℕ)
    (us : Fin ws.length → ι) (hb : ∀ w ∈ ws, w < 2 ^ n)
    (hi : ∀ (i : Fin ws.length) (j : Fin n),
      fn (us i) (unpack d (ts j).1) (unit (ts j).2.1) (ts j).2.2 = unpack n (ws.get i) j) :
    SampleBlock ts fn ws := by
  refine ⟨hb,fun w hw => ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
  exact ⟨us i,funext (hi i)⟩

theorem splitRank {rows : Rows d e} {ls rs : List ℕ}
    (cr : ∀ x y, cross A.s x y = ev rows x y)
    (hl : SampleBlock ts (leftSide r.T r.C) ls)
    (hr : SampleBlock ts (rightSide rows) rs) (hb : m ≤ bitRank (ls ++ rs)) :
    m ≤ Module.finrank F (LinearMap.range (equations r)) := by
  letI : Finite (ActionData d e k) := Module.finite_of_finite F
  letI : Finite (Vec e →ₗ[F] Vec k) := Module.finite_of_finite F
  letI : Module.Finite F (X d e h k) := Module.Finite.of_finite
  refine hb.trans (rank_samples (equations r) (measure ts) (ls ++ rs) ?_ ?_)
  · intro w hw
    exact (List.mem_append.mp hw).elim (hl.1 w) (hr.1 w)
  · intro i
    rcases List.mem_append.mp (List.get_mem (ls ++ rs) i) with hw|hw
    · obtain ⟨u,hu⟩ := hl.2 _ hw
      refine ⟨(⟨u,0,0⟩ : Column d e h k).val,?_⟩
      rw [← hu]
      apply congrArg (measure ts)
      funext x y
      rw [test_eq cr]
      simp [residual,leftSide]
    · obtain ⟨u,hu⟩ := hr.2 _ hw
      refine ⟨(⟨fun _ => [],u.1,u.2⟩ : Column d e h k).val,?_⟩
      rw [← hu]
      apply congrArg (measure ts)
      funext x y
      rw [test_eq cr]
      have hv (x y : Vec d) : ev (fun _ : Fin h => []) x y = 0 := by
        funext i
        simp [ev,evalRow]
      simp [residual,rightSide,hv]

#print axioms sampleBlock
#print axioms splitRank
end Gruppen2048.Binary.Fourth.Layer.Probe
