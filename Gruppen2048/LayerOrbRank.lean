module

public import Gruppen2048.LayerOrbSpace
public import Gruppen2048.CubicSolveRank

/-! Eine beliebige Auswahl von Gleichungen und Testspalten reicht für
eine obere Dimensionsschranke. Die Auswahl ist nur ein Zeuge. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Pairing

variable {d e h k n : ℕ}

abbrev Sample := ℕ × ℕ × ℕ

/-- 0 für Alternieren, 1 für das erste und 2 für das zweite Gesetz. -/
def test (A : Datum d e h) (q : Vec d → Vec e) (t : Sample) (u : Ambient d e h) : F :=
  let v := unpack d t.2.1
  let w := unpack e t.2.2
  if t.1 = 0 then u.2 w w 0
  else if t.1 = 1 then u.1.2 v (A.S w) 0 + u.1.1 (A.B v w) 0
  else u.2 (q v) w 0 + (u.1.1 (A.B v w) 0 + u.1.2 v (A.B v w) 0)

def tests (A : Datum d e h) (q : Vec d → Vec e) (ts : Fin n → Sample) :
    Ambient d e h →ₗ[F] Vec n where
  toFun u i := test A q (ts i) u
  map_add' u v := by
    funext i
    simp only [test,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,Pi.add_apply]
    split_ifs <;> abel
  map_smul' c u := by
    funext i
    simp only [test,Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,Pi.smul_apply,
      RingHom.id_apply]
    split_ifs <;> simp only [smul_add]

theorem allowed_le_ker (A : Datum d e h) (q : Vec d → Vec e) (hq : ∀ x, quad A.s x = q x)
    (ts : Fin n → Sample) : allowed A ≤ LinearMap.ker (tests A q ts) := by
  intro u hu
  change Equations _ _ _ _ _ _ at hu
  refine LinearMap.mem_ker.mpr (funext fun i => ?_)
  change test A q (ts i) u = 0
  have twiceF : ∀ a : F, a+a = 0 := by decide +kernel
  simp only [test,← hq,hu.alt,hu.first,hu.second,Pi.add_apply,Pi.zero_apply,
     twiceF,ite_self]

abbrev Coord (d e h : ℕ) := (Option (Fin d) × Fin h) ⊕ (Fin e × Fin e)

def sampleUnit : Coord d e h → Ambient d e h
  | .inl (i,j) => (solveUnit i j,0)
  | .inr (i,j) => (0,(solveUnit (some i) j).2)

private theorem dim_bound {W : Type} [AddCommMonoid W] [Module F W] [Module.Finite F W]
    (U : Submodule F W) (L : W →ₗ[F] Vec n) (hle : U ≤ LinearMap.ker L)
    (ws : List ℕ) (hb : ∀ w ∈ ws, w < 2 ^ n)
    (hi : ∀ i : Fin ws.length, ∃ u, L u = unpack n (ws.get i)) :
    Module.finrank F U + bitRank ws ≤ Module.finrank F W := by
  let _ := Module.addCommMonoidToAddCommGroup F (M := W)
  have he : Submodule.span F {v | v ∈ ws.map (unpack n)} ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
    exact hi i
  rw [bitRank_eq _ _ hb,add_comm]
  exact (Nat.add_le_add (Submodule.finrank_mono he) (Submodule.finrank_mono hle)).trans_eq
    (LinearMap.finrank_range_add_finrank_ker L)

theorem ambient_dim : Module.finrank F (Ambient d e h) = h + d*h + e*e := by
  unfold Ambient Scalars ActionData
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_linearMap,
    Module.finrank_linearMap,Module.finrank_linearMap,Module.finrank_linearMap,
    Module.finrank_linearMap]
  simp

theorem certificate (A : Datum d e h) (q : Vec d → Vec e) (hq : ∀ x, quad A.s x = q x)
    (ts : Fin n → Sample) (ws : List ℕ) (us : Fin ws.length → Coord d e h)
    (hb : ∀ w ∈ ws, w < 2^n)
    (hi : ∀ (i : Fin ws.length) (j : Fin n),
      test A q (ts j) (sampleUnit (us i)) = unpack n (ws.get i) j)
    (hr : h + d*h + e*e ≤ k + bitRank ws) : Module.finrank F (allowed A) ≤ k := by
  have hh := dim_bound (allowed A) (tests A q ts) (allowed_le_ker A q hq ts) ws hb
    (fun i => ⟨sampleUnit (us i),funext (hi i)⟩)
  rw [ambient_dim] at hh
  exact Nat.le_of_add_le_add_right (hh.trans hr)

#print axioms certificate

end Gruppen2048.Binary.Fourth.Layer.Orb
