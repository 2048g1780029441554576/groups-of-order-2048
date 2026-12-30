module

public import Gruppen2048.LayerProbes

/-! Die gemeinsame Matrix wird mit den Scherspalten und genau den
gewählten freien Spalten geprüft. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Probe

open Third Third.Pairing Sparse Start

variable {d e h k m n l : ℕ} {A : Datum d e h} {r : Next A k}
    {M : Type} [AddCommMonoid M] [Module F M]

def combine (u : Fin n → M) : Vec n →ₗ[F] M where
  toFun x := ∑ i, x i • u i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [smul_smul,Finset.smul_sum]

theorem combine_unit (u : Fin n → M) (i : Fin n) : combine u (unit i) = u i := by
  change (∑ j, unit i j • u j) = _
  simp [unit,ite_smul]

theorem combine_mem (u : Fin n → M) (L : Submodule F M) (hu : ∀ i, u i ∈ L) (x : Vec n) :
    combine u x ∈ L := by
  change (∑ i, x i • u i) ∈ L
  exact L.sum_mem fun i _ => L.smul_mem (x i) (hu i)

def frees (cs : Fin n → Column d e h k) :=
  combine fun i => (cs i).val

abbrev XCoord (d e h k : ℕ) :=
  (Pair d × Fin h) ⊕ ((Fin e × Fin k) ⊕ (Fin d × Fin e × Fin k))

def xbit (u : X d e h k) : XCoord d e h k → F
  | .inl (p,i) => u.1 p i
  | .inr (.inl (j,i)) => u.2.1 (unit j) i
  | .inr (.inr (v,j,i)) => u.2.2 (unit v) (unit j) i

def xproj (ts : Fin m → XCoord d e h k) : X d e h k →ₗ[F] Vec m where
  toFun u i := xbit u (ts i)
  map_add' x y := by
    funext i
    change xbit _ _ = xbit _ _ + xbit _ _
    rcases ts i with ⟨_,_⟩|⟨_,_⟩|⟨_,_,_⟩ <;> rfl
  map_smul' c x := by
    funext i
    change xbit _ _ = c • xbit _ _
    rcases ts i with ⟨_,_⟩|⟨_,_⟩|⟨_,_,_⟩ <;> rfl

def moved (rows : Rows d e) (r : Next A k) (p : Params d e h k) : X d e h k :=
  (columns (fun x => p.2.1 (ev rows x x) + (A.S (p.1 x) + A.B x (p.1 x))),
    r.T.comp p.2.1 + p.2.2.comp A.S,shearAction r p)

variable {rows : Rows d e} (cr : ∀ x y, cross A.s x y = ev rows x y)

include cr in
theorem moved_eq (p : Params d e h k) : moved rows r p = shearMatrix r p := by
  simp only [moved,← cr]
  rfl

def jointCol (rows : Rows d e) (r : Next A k) (cs : Fin n → Column d e h k) :
    Fin n ⊕ Params d e h k → X d e h k
  | .inl i => (cs i).val
  | .inr p => moved rows r p

include cr in
theorem joint_rank (cs : Fin n → Column d e h k) (ts : Fin m → XCoord d e h k)
    (ws : List ℕ) (ps : Fin ws.length → Fin n ⊕ Params d e h k)
    (hb : ∀ w ∈ ws, w < 2 ^ m)
    (hi : ∀ (i : Fin ws.length) (j : Fin m),
      xbit (jointCol rows r cs (ps i)) (ts j) = unpack m (ws.get i) j)
    (hr : l ≤ bitRank ws) : l ≤ Module.finrank F (LinearMap.range (joint r (frees cs))) := by
  refine hr.trans (rank_samples _ (xproj ts) ws hb fun i => ?_)
  have he : jointCol rows r cs (ps i) ∈ LinearMap.range (joint r (frees cs)) := by
    cases ps i with
    | inl j =>
      refine ⟨(unit j,0),?_⟩
      change frees cs (unit j) + shearMatrix r 0 = (cs j).val
      rw [frees,combine_unit,map_zero,add_zero]
    | inr p =>
      refine ⟨(0,p),?_⟩
      change frees cs 0 + shearMatrix r p = moved rows r p
      rw [map_zero,zero_add,moved_eq cr]
  obtain ⟨v,hv⟩ := he
  exact ⟨v,by rw [hv]; exact funext (hi i)⟩

#print axioms joint_rank

end Gruppen2048.Binary.Fourth.Layer.Probe
