module

public import Gruppen2048.LayerJoint

/-! Vollständige Restscherungen und Dimensionsformeln. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Probe

open Third Third.Pairing Sparse Start

variable {d e h k m n l : ℕ} {A : Datum d e h} {r : Next A k}

abbrev PCoord (d e h k : ℕ) :=
  (Fin d × Fin e) ⊕ ((Fin e × Fin h) ⊕ (Fin h × Fin k))

def pbit (u : Params d e h k) : PCoord d e h k → F
  | .inl (j,i) => u.1 (unit j) i
  | .inr (.inl (j,i)) => u.2.1 (unit j) i
  | .inr (.inr (j,i)) => u.2.2 (unit j) i

def pproj (ts : Fin m → PCoord d e h k) : Vec n × Params d e h k →ₗ[F] Vec m where
  toFun u i := pbit u.2 (ts i)
  map_add' x y := by
    funext i
    change pbit _ _ = pbit _ _ + pbit _ _
    rcases ts i with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> rfl
  map_smul' c x := by
    funext i
    change pbit _ _ = c • pbit _ _
    rcases ts i with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> rfl

theorem rest_rank (us : Fin l → Params d e h k) (ts : Fin m → PCoord d e h k)
    (ws : List ℕ) (hl : ws.length = l) (hb : ∀ w ∈ ws, w < 2 ^ m)
    (hi : ∀ (i : Fin ws.length) (j : Fin m),
      pbit (us (i.cast hl)) (ts j) = unpack m (ws.get i) j)
    (hr : l ≤ bitRank ws) : l ≤ Module.finrank F (LinearMap.range (padRest (n:=n) (combine us))) := by
  refine hr.trans (rank_samples _ (pproj ts) ws hb fun i => ⟨unit (i.cast hl),?_⟩)
  funext j
  change pbit (combine us (unit (i.cast hl))) (ts j) = _
  rw [combine_unit]
  exact hi i j

theorem in_rest {rows : Rows d e} (cr : ∀ x y, cross A.s x y = ev rows x y)
    (p : Params d e h k)
    (ha : ∀ (i : Fin (2^d)) (a : Fin h),
      let x := unpack d i.val
      (p.2.1 (ev rows x x) + (A.S (p.1 x) + A.B x (p.1 x))) a = 0)
    (hb : ∀ (j : Fin (2^e)) (a : Fin k), (moved rows r p).2.1 (unpack e j.val) a = 0)
    (hc : ∀ (i : Fin (2^d)) (j : Fin (2^e)) (a : Fin k),
      (moved rows r p).2.2 (unpack d i.val) (unpack e j.val) a = 0) :
    p ∈ LinearMap.ker (shearMatrix r) := by
  rw [LinearMap.mem_ker,← moved_eq cr]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have he : (fun x => p.2.1 (ev rows x x) + (A.S (p.1 x) + A.B x (p.1 x))) =
        diag (0 : Pair d → Vec h) := by
      funext x
      obtain ⟨i,rfl⟩ := (unpack_bijective d).2 x
      rw [diag_zero]
      exact funext (ha i)
    simp only [moved,he,columns_diag,Prod.fst_zero]
  · refine LinearMap.ext fun y => ?_
    obtain ⟨j,rfl⟩ := (unpack_bijective e).2 y
    exact funext (hb j)
  · refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    obtain ⟨i,rfl⟩ := (unpack_bijective d).2 x
    obtain ⟨j,rfl⟩ := (unpack_bijective e).2 y
    exact funext (hc i j)

theorem xdim : Module.finrank F (X d e h k) =
    Fintype.card (Pair d) * h + (e*k + d*(e*k)) := by
  letI : Finite (ActionData d e k) := Module.finite_of_finite F
  letI : Finite (Vec e →ₗ[F] Vec k) := Module.finite_of_finite F
  letI : Module.Finite F ((Vec e →ₗ[F] Vec k) × ActionData d e k) := Module.Finite.of_finite
  unfold X ActionData
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_linearMap,
    Module.finrank_linearMap,Module.finrank_linearMap]
  simp [Module.finrank_pi_fintype]

theorem pdim : Module.finrank F (Params d e h k) = d*e + (e*h + h*k) := by
  unfold Params
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_linearMap,
    Module.finrank_linearMap,Module.finrank_linearMap]
  simp

#print axioms rest_rank
#print axioms in_rest

end Gruppen2048.Binary.Fourth.Layer.Probe
