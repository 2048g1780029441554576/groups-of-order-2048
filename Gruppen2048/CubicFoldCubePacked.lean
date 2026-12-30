module

public import Gruppen2048.CubicFoldCubeSorted

/-! Test inclusion against one shared span mask, even when the words
in the smaller basis have high bits beyond the target dimension. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Peel

def submask (d : ℕ) (xs ys : Rows) :=
  xs.all fun x => (spanMask d ys).testBit (x % 2^(d+1))

theorem submask_eq (d : ℕ) (xs ys : Rows) :
    submask d xs ys = true ↔ carrier d xs ≤ carrier d ys := by
  rw [submask,List.all_eq_true,carrier,Submodule.span_le]
  constructor
  · intro h w hw
    obtain ⟨x,hx,he⟩ := hw
    have hm := ((spanMask_testBit d ys _).mp (h x hx)).2
    rw [mod_unpacked,← he,LinearEquiv.symm_apply_apply] at hm
    exact hm
  · intro h x hx
    rw [spanMask_testBit,mod_unpacked]
    exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _),h ⟨x,hx,(targetCodec d).apply_symm_apply _⟩⟩

def under (d : ℕ) (a b : Record) :=
  decide (b.basis.length < a.basis.length) && submask d b.basis a.basis

theorem under_eq {d : ℕ} {a : Record} {gs vs : Rows}
    (h : Record.valid d gs vs a = true) : under d a = Record.smaller d a := by
  simp only [Record.valid,Bool.and_eq_true,beq_iff_eq] at h
  funext b
  apply Bool.eq_iff_iff.mpr
  rw [under,Record.smaller,Bool.and_eq_true,Bool.and_eq_true,submask_eq,
    carrier_le_iff,h.1.1.1.1,beq_iff_eq]

theorem packed {d m k n : ℕ} {ps : Places} {gs vs : Rows} {a : Record} {rows : List Record}
    (h : gainBelow d m k ps (tests d) gs a.basis vs = n)
    (hc : (let prev := rows.filter (under d a)
      Record.valid d gs vs a &&
        prev.length == properCount a.basis.length a.cols &&
        Desk.sorted (2^(2^(d+1))) 0 (prev.map (fun b => spanMask d b.basis)).reverse &&
        (prev.map Record.amount).sum + a.amount == n) = true)
    (ht : Record.table d m k ps (tests d) gs vs rows = true) :
    Record.table d m k ps (tests d) gs vs (a :: rows) = true := by
  refine ordered h ?_ ht
  have ha := hc
  simp only [Bool.and_eq_true] at ha
  rw [under_eq ha.1.1.1] at hc
  exact hc

end Gruppen2048.Binary.Third.Pairing.Fold.Peel
