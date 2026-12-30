module

public import Gruppen2048.LayerMotionRest
public import Gruppen2048.CubicRawSpan

/-! Die gemeinsamen Scherspalten der obersten Schicht als gepackte Wörter. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Packed

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Third.Pairing

variable {m : ℕ}

abbrev LastSlot (d e h k : ℕ) := (Fin e × Fin k) ⊕ (Fin d × Fin h)

def lastPair : LastSlot d e h k → (Vec e →ₗ[F] Vec k) × (Vec d →ₗ[F] Vec h)
  | .inl (i,j) => (spoke i (unit j),0)
  | .inr (i,j) => (0,spoke i (unit j))

def lastValue (rows : Sparse.Rows d e) (T : Vec h →ₗ[F] Vec k) (C : ActionData d h k)
    (u : LastSlot d e h k) (v : Vec d) :=
  let p := lastPair u
  p.1 (Sparse.ev rows v v) + (T (p.2 v) + C v (p.2 v))

theorem last_cert {rows : Sparse.Rows d e} (cr : ∀ x y, cross A.s x y = Sparse.ev rows x y)
    (G : Grid d k m) (ws : List ℕ) (ps : Fin ws.length → LastSlot d e h k)
    (hp : ∀ u, ∃ i, ps i = u)
    (he : ∀ i j, columns (lastValue rows r.T r.C (ps i)) (G.slot j).1 (G.slot j).2 =
      unpack m (ws.get i) j) : G.Cert (J A.s 1 r.T r.C) ws := by
  let L := lastMap A.s 1 r.T r.C
  let F' := G.flat.comp L
  have hh (i) : F' (lastPair (ps i)) = unpack m (ws.get i) := by
    have hl : lastMotion A.s 1 r.T r.C (lastPair (ps i)) =
        lastValue rows r.T r.C (ps i) := by
      funext v
      rw [lastMotion,quad,cr]
      rfl
    change G.flat (columns (lastMotion A.s 1 r.T r.C _)) = _
    rw [hl]
    exact funext (he i)
  apply G.cert
  · exact fun i => ⟨_,LinearMap.mem_range_self L _,hh i⟩
  have hm (u) : F' (lastPair u) ∈ Eval.span m ws := by
    obtain ⟨i,rfl⟩ := hp u
    rw [hh]
    exact Grid.entry ws i
  rintro _ ⟨⟨a,b⟩,rfl⟩
  let X := F'.comp (LinearMap.inl F (Vec e →ₗ[F] Vec k) (Vec d →ₗ[F] Vec h))
  let Y := F'.comp (LinearMap.inr F (Vec e →ₗ[F] Vec k) (Vec d →ₗ[F] Vec h))
  have hx : LinearMap.range X ≤ Eval.span m ws := by
    rw [range_eq_span_spoke (LinearEquiv.refl F (Vec k))]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,rfl⟩
    exact hm (.inl (i,j))
  have hy : LinearMap.range Y ≤ Eval.span m ws := by
    rw [range_eq_span_spoke (LinearEquiv.refl F (Vec h))]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,rfl⟩
    exact hm (.inr (i,j))
  change F' (a,b) ∈ _
  rw [show (a,b) = (a,0)+(0,b) by simp,map_add]
  exact Submodule.add_mem _ (hx (LinearMap.mem_range_self X a)) (hy (LinearMap.mem_range_self Y b))

#print axioms last_cert

end Gruppen2048.Binary.Fourth.Layer.Packed
