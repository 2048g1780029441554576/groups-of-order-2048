module

public import Gruppen2048.PcSpaceTail
public import Gruppen2048.PcFramePerm

/-! Die Wirkung auf dem Quotienten durch die erste Koordinate ist der
untere rechte Block der Matrix. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

open Gruppen2048.PC.Plane

variable {e d : ℕ} {cs : List ℕ}

def shorten (cs : List ℕ) := cs.tail.map (fun x => x >>> 1)

def validLine (e : ℕ) (cs : List ℕ) : Bool :=
  matrixValid (e+1) cs && cs[0]! == 1 && matrixValid e (shorten cs)

theorem encodes_matrix {g : BasisChange d} (he : g.toLinearMap = bitMap d cs)
    (hv : matrixValid d cs = true) : Encodes g cs := by
  obtain ⟨hl,hb⟩ := matrixValid_spec hv
  refine ⟨hl,hb,fun i => ?_⟩
  change g.toLinearMap (unit i) = _
  rw [he, bitMap_unit]

theorem validLine_spec (hv : validLine e cs = true) :
    matrixValid (e+1) cs = true ∧ cs[0]! = 1 ∧ matrixValid e (shorten cs) = true := by
  simpa only [validLine, Bool.and_eq_true, beq_iff_eq, and_assoc] using hv

theorem dropFirst_unit (i : Fin e) : dropFirst e (unit i.succ) = unit i := by
  funext j
  simp [unit]

theorem encodes_fixed {g : BasisChange (e+1)} (he : g.toLinearMap = bitMap (e+1) cs)
    (hv : validLine e cs = true) : g (unit 0) = unit 0 := by
  obtain ⟨hm,hc,_⟩ := validLine_spec hv
  rw [(encodes_matrix he hm).2.2, Fin.val_zero, hc]
  exact unpack_pow (0 : Fin (e+1))

theorem encodes_short {g : BasisChange (e+1)} {b : BasisChange e}
    (he : g.toLinearMap = bitMap (e+1) cs)
    (hs : ∀ v, dropFirst e (g v) = b (dropFirst e v))
    (hv : validLine e cs = true) : Encodes b (shorten cs) := by
  obtain ⟨hm,_,hq⟩ := validLine_spec hv
  obtain ⟨hl,hb⟩ := matrixValid_spec hq
  have hc := (matrixValid_spec hm).1
  refine ⟨hl,hb,fun i => ?_⟩
  have hi : i.val < cs.tail.length := by simp [hc]
  have ht : cs.tail[i.val]! = cs[i.val+1]! := by
    cases cs with
    | nil => simp at hi
    | cons x xs => simp [List.getElem!_eq_getElem?_getD]
  rw [← dropFirst_unit i, ← hs, (encodes_matrix he hm).2.2, dropFirst_unpack,
    shorten, entry_map _ hi, ht]
  rfl

end Gruppen2048.Binary.Space
