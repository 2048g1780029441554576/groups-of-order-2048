module
public import Gruppen2048.FlatLImageWord

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

open Binary
def invTag (s : Node) (k : U) : U :=
  ⟨((0x4c80006880004c80006880000400002000000400002004ecdc8dec4c86acf88fac6886100400506002100c00d02002026006022000004c84c000800068868000801a00801a008000200200000008000008000000008000008f93948fa54c8f9ab08fac6880c84000d02006100406014006080806022006800086800080004c801300800068801a0082000002000000002000080000000080004c80006880004c8000688000040000200000040000200202600602200000200200000f93948fa54c8f9ab08fac6880c84000d02006100406014006080806022006800086800080004c801300800068801a008200000200000000200008000000008 >>> (24*s.val+3*k.val))%8),by omega⟩

theorem inv_ok : ∀ s a, has s a = true → tab s (invTag s a) = a := by decide +kernel

theorem bits_ok : ∀ s x, ∀ k : Fin 4, (invTag s (tab s x)).val.testBit k.val =
    (decide (k.val < rank (row s)) && x.val.testBit k.val) := by decide +kernel

theorem same_tab : ∀ s, ∀ x y : U, (∀ k : Fin 4, k.val < rank (row s) →
    x.val.testBit k.val = y.val.testBit k.val) → tab s x = tab s y := by decide +kernel

theorem inc : ∀ i, ∀ x y : U, x.val < dimN i → y.val < dimN i →
    (add x y).val < dimN i ∧ cval i (add x y) = (cval i x ^^ cval i y) := by decide +kernel

theorem valid_op : ∀ i m, enabled i m → enabled i (op i (key i m)) := by decide +kernel

theorem link_next (s : Node) (m : Move) (h : enabled (idx s) m)
    (hy : has s (Y m) = true) : ∃ t, Link s m t := by
  let i := idx s
  let b := key i m
  let n := op i b
  obtain ⟨he,hj,hh⟩ := same_key (idx s) m h
  obtain ⟨hr,hd,ht⟩ := next_ok s b (valid_op _ _ h) (he ▸ hy)
  refine ⟨nextNode s b,hr,hd.trans hj.symm,fun x => ?_⟩
  have hb := (state_ok s).2.2.1 x
  have ha : (adjust (idx s) m (tab s x)).val < dimN (idx s) := by
    unfold adjust
    split
    · exact (inc _ _ _ hb h.1).1
    exact hb
  obtain ⟨h₁,h₂⟩ := hh _ ha
  dsimp only
  rw [h₁,h₂]
  have hu : adjust (idx s) m (tab s x) = adjust (idx s) n (tab s x) := by
    unfold adjust
    rw [he]
  rw [hu]
  exact ht x

def Valid (i : I) (w : Fin 256) : Prop :=
  let f := fun a : U => w.val.testBit a.val
  f 0 = true ∧ (∀ a, f a = true → a.val < dimN i) ∧
    (∃ a, f a = true ∧ bval i a = true) ∧
    ∀ a b, f a = true → f b = true → f (add a b) = true
instance (i w) : Decidable (Valid i w) := by unfold Valid; dsimp only; infer_instance

def Covers (i : I) := ∀ w : Fin 256, Valid i w → ∃ s, idx s = i ∧
    ∀ a : U, w.val.testBit a.val = has s a
instance (i : I) : Decidable (Covers i) := by unfold Covers; infer_instance

private theorem cover_0 : Covers 0 := by decide +kernel
private theorem cover_1 : Covers 1 := by decide +kernel
private theorem cover_2 : Covers 2 := by decide +kernel
private theorem cover_3 : Covers 3 := by decide +kernel
private theorem cover_4 : Covers 4 := by decide +kernel
private theorem cover_5 : Covers 5 := by decide +kernel
private theorem cover_6 : Covers 6 := by decide +kernel
private theorem cover_7 : Covers 7 := by decide +kernel
private theorem cover_8 : Covers 8 := by decide +kernel
private theorem cover_9 : Covers 9 := by decide +kernel
private theorem cover_10 : Covers 10 := by decide +kernel
private theorem cover_11 : Covers 11 := by decide +kernel
private theorem cover_12 : Covers 12 := by decide +kernel
private theorem cover_13 : Covers 13 := by decide +kernel
private theorem cover_14 : Covers 14 := by decide +kernel
private theorem cover_15 : Covers 15 := by decide +kernel

theorem cover : ∀ i, Covers i := by
  intro i
  fin_cases i
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15


theorem c0 : ∀ i, cval i 0 = false := by decide +kernel
theorem zadd : ∀ a, add a 0 = a := by decide +kernel
theorem bitadd : ∀ a b, ∀ i : Fin 4,
    (add a b).val.testBit i.val = (a.val.testBit i.val ^^ b.val.testBit i.val) := by decide +kernel


end Gruppen2048.Flat.L
