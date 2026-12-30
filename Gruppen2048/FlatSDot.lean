module
public import Gruppen2048.FlatSPullAll

@[expose] public section
namespace Gruppen2048.Flat.S

open Binary Mask

theorem dot_gate (a : Bits) (i : Pos) (j : ℕ) (s : Pos → Bool) :
    dot (gate 15 (i.val,j) a) s = dot a s + field (ctrl a j)*field (s i) := by
  unfold dot
  simp only [gate_weight,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_eq_single i]
  · simp
  intro k hk
  simp [show i.val ≠ k.val from fun he => hk (Fin.ext he).symm]

theorem dot_pull (a : Bits) (s : Pos → Bool) (i j : Pos) :
    dot a (pullGate (i.val,j.val) s) = dot a s + weight a j*field (s i) := by
  have he (k : Pos) :
      field (pullGate (i.val,j.val) s k) = field (s k) + if j = k then field (s i) else 0 := by
    by_cases h : j = k
    · subst k
      simp [pullGate,Nat.mod_eq_of_lt i.isLt,field_add]
    simp [pullGate,h,show j.val ≠ k.val from fun e => h (Fin.ext e)]
  unfold dot
  simp only [he,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_eq_single j]
  · simp
  intro k hk
  simp [Ne.symm hk]

theorem dot_word (w : Word) (h : ∀ g ∈ w, g.1 < 15 ∧ g.2 < 15) (a : Bits) (s : Pos → Bool) :
    dot (Mask.act 15 w a) s = dot a (pullWord w s) := by
  induction w generalizing a with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨i,j⟩ := g
    obtain ⟨hi,hj⟩ := h (i,j) (by simp)
    rw [Mask.act,pullWord,ih (fun g hg => h _ (List.mem_cons_of_mem _ hg))]
    rw [dot_gate a ⟨i,hi⟩,dot_pull a _ ⟨i,hi⟩ ⟨j,hj⟩]
    simp [ctrl,weight,hj]

theorem act_shear (a : Bits) {i j : D} (h : i ≠ j) (x : X) :
    valQ (form (Mask.act 15 (shear 5 i.val j.val) a)) x =
      valQ (form a) (transv i j h x) := by
  rw [val_dot,val_dot,dot_word _ (bound_shear i j),pull_shear h]

theorem act_toggle (a : Bits) (i : Pos) (x : X) :
    valQ (form (Mask.act 15 [(i.val,15)] a)) x = (valQ (form a) x ^^ mon x i) := by
  rw [val_dot,val_dot,Mask.act,Mask.act,dot_gate a i,bool_add]
  simp [ctrl,show field true = 1 from rfl]

theorem mon₀ (x : X) : mon x 0 = bool (x 0) := by
  change (bool (x 0) && bool (x 0)) = _
  simp

theorem mon₁ (x : X) : mon x 1 = (bool (x 0) && bool (x 1)) := rfl

end Gruppen2048.Flat.S
