module

public import Gruppen2048.LayerRootRowSwitchSpace
public import Gruppen2048.LayerSwitchBlock

/-! Every nonzero word in the generator span determines one good scalar tensor. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Pairing Orb Switch Eval

variable {h : ℕ} (A : Datum 3 4 h)

theorem member_injective : Function.Injective (member A) := by
  intro x y he
  exact next_ext (congrArg (fun z : allowed A => z.val.1.1) he)
    (congrArg (fun z : allowed A => z.val.1.2) he)

theorem member_ne (x : Next A 1) : member A x ≠ 0 := by
  intro he
  have ht : x.T = 0 := congrArg (fun z : allowed A => z.val.1.1) he
  have hc : x.C = 0 := congrArg (fun z : allowed A => z.val.1.2) he
  apply (full_iff_support x.T x.C).mp x.full
  rw [supportMap_range_eq_bot,ht,hc]
  exact ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem member_of_nonzero (x : allowed A) (hn : code A x ≠ 0) :
    ∃ r : Next A 1, member A r = x := by
  have hf : Full x.val.1.1 x.val.1.2 := by
    rw [full_iff_support,ne_eq,supportMap_range_eq_bot]
    rintro ⟨ht,hc⟩
    apply hn
    funext i
    change bit x.val.1 ((rays h).get i) = 0
    unfold bit
    split
    · rw [hc]; rfl
    · rw [ht]; rfl
  exact ⟨⟨x.val.1.1,x.val.1.2,x.val.2,hf,x.property⟩,rfl⟩

abbrev Words (h : ℕ) (ws : List ℕ) :=
  {z : Vec (rays h).length // z ∈ Submodule.span F (Pairing.values (rays h).length ws) ∧ z ≠ 0}

variable {A} {ws : List ℕ}

def toWord (hc : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays h).length ws) ∧ Function.Injective (code A))
    (x : Next A 1) : Words h ws :=
  ⟨code A (member A x), by rw [← hc.1]; exact ⟨_,rfl⟩,
    fun he => member_ne A x (hc.2 (he.trans (map_zero _).symm))⟩

theorem bijective (hc : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays h).length ws) ∧ Function.Injective (code A)) :
    Function.Bijective (toWord hc) := by
  constructor
  · intro x y he
    exact member_injective A (hc.2 (congrArg Subtype.val he))
  · rintro ⟨z,hz,hn⟩
    rw [← hc.1] at hz
    obtain ⟨x,rfl⟩ := hz
    obtain ⟨r,rfl⟩ := member_of_nonzero A x hn
    exact ⟨r,rfl⟩

noncomputable def tensorWords (hs : Module.finrank F (solveSpace A.s) = h)
    (hc : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays h).length ws) ∧ Function.Injective (code A)) :
    {m : Tensor A.s // m.good} ≃ Words h ws :=
  (allTensors A hs).symm.trans (Equiv.ofBijective (toWord hc) (bijective hc))

theorem span_words (n : ℕ) (ws : List ℕ) :
    Submodule.span F (Pairing.values n ws) = LinearMap.range (matrix n ws.length ws) := by
  rw [matrix_range,span]
  congr 1
  ext x
  exact List.mem_map.symm

theorem exhaustive (z : Words h ws) :
    ∃ i : Fin (2^ws.length), z.val = unpack (rays h).length (runCols ws i.val) := by
  obtain ⟨z,hz,_⟩ := z
  rw [span_words] at hz
  obtain ⟨v,hv⟩ := hz
  obtain ⟨i,rfl⟩ := (unpack_bijective ws.length).surjective v
  exact ⟨i,hv.symm.trans (mul_eq _ _ _)⟩

#print axioms bijective
#print axioms tensorWords
#print axioms exhaustive

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
