module

public import Gruppen2048.QuarticFlatJointPad
public import Gruppen2048.QuarticFlatJointFree
public import Gruppen2048.QuarticFlatJointRank

/-! The bit rank of the concatenated columns is the rank of the abstract matrix. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {d m k b r : ℕ} {ps : Places} {ts : List Test}
    {g : BasisChange d} {C : Covec d} {X : Floor d r} {K : BasisChange k} {M : Marks d k}
    {t : Term k}
    {fs as us zs ns bs : List ℕ} {x c : ℕ}

variable {hp : GoodPlaces d m ps}

theorem pad_law (hp : GoodPlaces d m ps) (ts : List Test)
    (hc : unpack (d+1) c = targetMap d (C,0)) (p : Fin m) :
    unpack (width m t.rows.length k ts.length)
      (combine m t.rows.length k 0 0 0 0 (testCol d ps ts c p.val)) =
      encoded hp ts g C X K M t (0,0,0,0,basisCol hp p,0) := by
  have he : matrix g C X K M t (0,0,0,0,basisCol hp p,0) =
      (0,0,0,0,lawMap d (fixedCol (C,0) (basisCol hp p))) := by
    simp [matrix,defect]
    exact ⟨rfl,rfl⟩
  rw [encoded,LinearMap.comp_apply,he]
  apply combine_eq hp ts
  all_goals first | exact basis_test hp p ts hc | simp

theorem member {Y : Submodule F (Coeffs d)} (h : Span (coeffCodec hp) Y zs)
    {w} (hw : w ∈ zs) : ∃ v : Y, coeffCodec hp v.val = unpack m w := by
  let v := (coeffCodec hp).symm (unpack m w)
  have he : coeffCodec hp v = unpack m w := (coeffCodec hp).apply_symm_apply _
  have hv : v ∈ Y := by rw [← h.eq]; exact Submodule.subset_span ⟨_,hw,he⟩
  exact ⟨⟨v,hv⟩,he⟩

set_option maxHeartbeats 800000 in
theorem Spell.generates (h : Spell hp g C X K M fs as us zs ns c) (ht : TermWords t bs x) :
    Generates (encoded hp (tests d) g C X K M t) (columnsFor d m ps fs as us zs ns c bs x) := by
  unfold columnsFor
  dsimp only
  rw [ht.len,h.action.1]
  apply Generates.prod
  · apply Generates.sub h.slack
    intro w hw
    obtain ⟨u,hu⟩ := member h.slack hw
    exact ⟨u,hu,pad_zero hp _ hu⟩
  apply Generates.prod
  · apply Generates.parts _ atIndex (fun v => ⟨v,atIndex_sum _⟩)
    intro i
    apply Generates.sub h.lower
    intro w hw
    obtain ⟨u,hu⟩ := member h.lower hw
    exact ⟨u,hu,pad_left hp _ i hu (h.lower.bound w hw)⟩
  apply Generates.prod
  · apply Generates.parts _ atIndex (fun v => ⟨v,atIndex_sum _⟩)
    intro i
    apply Generates.sub h.lower
    intro w hw
    obtain ⟨u,hu⟩ := member h.lower hw
    exact ⟨u,hu,pad_right hp _ i hu (h.lower.bound w hw)⟩
  apply Generates.prod
  · apply Generates.sub h.lower
    intro w hw
    obtain ⟨u,hu⟩ := member h.lower hw
    exact ⟨u,hu,pad_lift hp _ h.moved hu⟩
  apply Generates.prod
  · apply Generates.units (coeffCodec hp)
    intro p
    exact pad_law hp _ h.char p
  apply Generates.parts _ spokeLinear (fun v => ⟨fun i => v (unit i),sum_spoke_unit _⟩)
  intro j
  apply Generates.units (coeffCodec hp)
  intro p
  exact h.free ht _ j p

def packedRank (d m : ℕ) (ps : Places) (fs as us zs ns : List ℕ) (c : ℕ) (bs : List ℕ) (x : ℕ) :=
  boundedRank (width m bs.length as.length (tests d).length)
    (columnsFor d m ps fs as us zs ns c bs x)

theorem Spell.packed (h : Spell hp g C X K M fs as us zs ns c) (ht : TermWords t bs x) :
    packedRank d m ps fs as us zs ns c bs x = rank g C X K M t := by
  rw [packedRank,ht.len,h.action.1,boundedRank_eq,h.generates ht,encoded,LinearMap.range_comp]
  exact finrank_map_of_injective _ (encode_inj hp (tests_cover d) _ _) _

set_option Elab.async false in
#print axioms Spell.packed

end Gruppen2048.Binary.Fourth.Flat.Joint
