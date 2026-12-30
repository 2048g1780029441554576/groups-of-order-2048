module

public import Gruppen2048.CubicFoldDesk

/-! Eliminate the high coordinates before appending the common low columns.
The low columns then supply a single shared list of pivots. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Peel

open BitRank

theorem rank_cons (x : ℕ) (xs : List ℕ) :
    bitRank (x :: xs) = if x = 0 then bitRank xs else bitRank (sweep x xs) + 1 := by
  have hl : (sweep x xs).length = xs.length := by simp [sweep_exec,sweepExec]
  unfold bitRank
  rw [hl]
  change Bool.casesOn (motive := fun _ => ℕ) (Nat.beq x 0)
    (go xs.length (sweep x xs) + 1) (go xs.length xs) = _
  cases h : Nat.beq x 0 with
  | false =>
    have hn : x ≠ 0 := fun he => Bool.false_ne_true (h.symm.trans (Nat.beq_eq.mpr he))
    rw [ite_eq_right hn]
  | true => rw [ite_eq_left (Nat.beq_eq.mp h)]

theorem rank_perm {xs ys : List ℕ} (h : xs.Perm ys) : bitRank xs = bitRank ys := by
  let n := xs.sum + 1
  have hb (x) (hx : x ∈ xs) : x < 2^n :=
    (List.single_le_sum (fun a _ => Nat.zero_le a) x hx).trans_lt
      ((Nat.lt_succ_self _).trans (Nat.lt_two_pow_self))
  rw [bitRank_eq n xs hb,bitRank_eq n ys (fun y hy => hb y (h.mem_iff.mpr hy))]
  have he : {v | v ∈ xs.map (unpack n)} = {v | v ∈ ys.map (unpack n)} := by
    ext v
    exact (h.map (unpack n)).mem_iff
  rw [he]

theorem low_clear {x y a : ℕ} (hx : 2^a ≤ x) (hy : y < 2^a) : clear x y = y := by
  have h : y ≤ x ^^^ y := by
    by_contra! h
    have hh := Nat.xor_lt_two_pow (h.trans hy) hy
    rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at hh
    exact hx.not_gt hh
  change y ≤ Nat.xor x y at h
  unfold clear
  rw [Nat.ble_eq.mpr h]

theorem low_sweep {x a : ℕ} {ys : List ℕ} (hx : 2^a ≤ x)
    (hy : ∀ y ∈ ys, y < 2^a) : sweep x ys = ys := by
  rw [sweep_exec,sweepExec]
  exact List.map_congr_left (fun y h => low_clear hx (hy y h)) |>.trans (List.map_id _)

noncomputable def cut (a : ℕ) : ℕ → List ℕ → ℕ × List ℕ
  | 0, _ => (0,[])
  | _+1, [] => (0,[])
  | b+1, x :: xs =>
    if x < 2^a then
      let z := cut a b xs
      (z.1,x :: z.2)
    else
      let z := cut a b (sweep x xs)
      (z.1+1,z.2)

theorem cut_ok {a b : ℕ} {xs ys : List ℕ} (hl : xs.length = b)
    (hy : ∀ y ∈ ys, y < 2^a) :
    bitRank (xs ++ ys) = (cut a b xs).1 + bitRank (ys ++ (cut a b xs).2) := by
  induction b generalizing xs ys with
  | zero => simp [List.length_eq_zero_iff.mp hl,cut]
  | succ b ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      have hl' : xs.length = b := Nat.succ.inj hl
      rw [cut,List.cons_append]
      split
      next h =>
        have ht : ∀ y ∈ x :: ys, y < 2^a := List.forall_mem_cons.mpr ⟨h,hy⟩
        rw [rank_perm (List.perm_middle (a := x) (l₁ := xs) (l₂ := ys)).symm,
          ih hl' ht]
        simp only [List.cons_append]
        exact congrArg (_ + ·) (rank_perm List.perm_middle.symm)
      next h =>
        have hx := le_of_not_gt h
        have hn := (Nat.two_pow_pos a).trans_le hx
        have hh : (sweep x xs).length = b := by simp [sweep_exec,sweepExec,hl']
        have hs : sweep x (xs ++ ys) = sweep x xs ++ ys := by
          have h : sweep x (xs ++ ys) = sweep x xs ++ sweep x ys := by
            simp [sweep_exec,sweepExec]
          rw [h,low_sweep hx hy]
        rw [rank_cons,ite_eq_right hn.ne',hs,ih hh hy]
        dsimp only
        omega

noncomputable def pivots : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _+1, [] => []
  | b+1, x :: xs => if x = 0 then pivots b xs else x :: pivots b (sweep x xs)

def project (ps : List ℕ) (y : ℕ) := ps.foldl (fun u x => clear x u) y

theorem pivots_ok {b : ℕ} {xs : List ℕ} (hl : xs.length = b) (ys : List ℕ) :
    bitRank (xs ++ ys) = (pivots b xs).length + bitRank (ys.map (project (pivots b xs))) := by
  induction b generalizing xs ys with
  | zero => simp [List.length_eq_zero_iff.mp hl,pivots,show project [] = id from rfl]
  | succ b ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      have hl' : xs.length = b := Nat.succ.inj hl
      rw [pivots,List.cons_append,rank_cons]
      split
      · exact ih hl' ys
      · have hh : (sweep x xs).length = b := by simp [sweep_exec,sweepExec,hl']
        have hs : sweep x (xs ++ ys) = sweep x xs ++ sweep x ys := by
          simp [sweep_exec,sweepExec]
        rw [hs,ih hh,List.length_cons]
        have he : (sweep x ys).map (project (pivots b (sweep x xs))) =
            ys.map (project (x :: pivots b (sweep x xs))) := by
          rw [sweep_exec,sweepExec,List.map_map]
          rfl
        rw [he]
        omega

end Gruppen2048.Binary.Third.Pairing.Fold.Peel
