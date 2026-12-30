module

public import Gruppen2048.LayerChain

/-! Zeugen auf ausgewählten Teststellen für den Rang der Gleichungen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Probe

open Third Third.Pairing Sparse

variable {d e h k m n : ℕ} {A : Datum d e h} {r : Next A k}

structure Column (d e h k : ℕ) where
  rows : Rows d h
  sq : Vec e →ₗ[F] Vec k
  ac : ActionData d e k

def Column.val (c : Column d e h k) : X d e h k :=
  (fun p i => entry (c.rows i) p,c.sq,c.ac)

theorem Column.eval (c : Column d e h k) (x y : Vec d) :
    bil c.val.1 x y = ev c.rows x y := by
  funext i
  rw [bil,Finset.sum_apply]
  exact entry_sum (c.rows i) x y

def residual (rows : Rows d e) (T : Vec h →ₗ[F] Vec k) (C : ActionData d h k)
    (c : Column d e h k) (x y : Vec d) :=
  let p := ev c.rows x y + ev c.rows y x
  let q := ev rows x y + ev rows y x
  T p + (C x p + C y (ev c.rows x x)) +
    (c.sq q + (c.ac x q + c.ac y (ev rows x x)))

variable {rows : Rows d e} (cr : ∀ x y, cross A.s x y = ev rows x y)

include cr in
theorem test_eq (c : Column d e h k) (x y : Vec d) :
    equations r c.val x y = residual rows r.T r.C c x y := by
  change test r c.val x y = _
  simp only [test,pol_diag,c.eval,diag,quad,cr,residual]
  rfl

include cr in
theorem valid (c : Column d e h k)
    (hv : ∀ (i : Fin (2^d)) (j : Fin d) (a : Fin k),
       residual rows r.T r.C c (unpack d i.val) (unit j) a = 0) :
    c.val ∈ LinearMap.ker (equations r) := by
  apply LinearMap.mem_ker.mpr
  funext x y
  let f : Vec d →+ Vec k := {
    toFun := equations r c.val x
    map_zero' := by change test _ _ _ _ = _; simp [test,pol_diag,bil,cross]
    map_add' := by
      intro u v
      change test _ _ _ _ = test _ _ _ _ + test _ _ _ _
      simp only [test,pol_diag,bil,Pi.add_apply,add_mul,mul_add,add_smul,
        Finset.sum_add_distrib,cross_split_left,cross_split_right,map_add,LinearMap.add_apply]
      abel }
  change f y = 0
  rw [← vec_units y,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases scalar_cases (y j) with hj|hj
  · rw [hj,zero_smul,map_zero]
  · rw [hj,one_smul]
    change equations r c.val x (unit j) = 0
    obtain ⟨i,rfl⟩ := (unpack_bijective d).2 x
    rw [test_eq cr]
    exact funext (hv i j)

abbrev Sample (d k : ℕ) := ℕ × Fin d × Fin k

def measure (ts : Fin n → Sample d k) : Cochain d k →ₗ[F] Vec n where
  toFun c i := c (unpack d (ts i).1) (unit (ts i).2.1) (ts i).2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include cr in
theorem eq_rank (ts : Fin n → Sample d k) (ws : List ℕ)
    (cs : Fin ws.length → Column d e h k)
    (hb : ∀ w ∈ ws, w < 2 ^ n)
    (hi : ∀ (i : Fin ws.length) (j : Fin n),
      residual rows r.T r.C (cs i) (unpack d (ts j).1) (unit (ts j).2.1) (ts j).2.2 =
        unpack n (ws.get i) j)
    (hr : m ≤ bitRank ws) : m ≤ Module.finrank F (LinearMap.range (equations r)) := by
  letI : Finite (ActionData d e k) := Module.finite_of_finite F
  letI : Finite (Vec e →ₗ[F] Vec k) := Module.finite_of_finite F
  letI : Module.Finite F (X d e h k) := Module.Finite.of_finite
  refine hr.trans (rank_samples (equations r) (measure ts) ws hb fun i => ⟨(cs i).val,?_⟩)
  funext j
  change equations r (cs i).val _ _ _ = _
  rw [test_eq cr]
  exact hi i j

#print axioms eq_rank
#print axioms valid

end Gruppen2048.Binary.Fourth.Layer.Probe
