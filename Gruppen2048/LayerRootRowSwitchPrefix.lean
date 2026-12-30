module

public import Gruppen2048.LayerRootRowSwitchKernel

/-! The distinguished prefix is zero exactly when the extra row is zero. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Project

open Third Third.Pairing Third.Wide Switch Eval

variable {m n k : ℕ} {rs : List ℕ}

theorem initial_iff (hk : k ≤ n) (b : ℕ) :
    initial k (unpack n b) ↔ unpack k b = 0 := by
  induction k generalizing n b with
  | zero =>
    exact iff_of_true trivial (Subsingleton.elim _ _)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hx (j : ℕ) : Fin.tail (unpack (j+1) b) = unpack j (b >>> 1) :=
        funext (shift b)
      rw [initial,hx,ih (Nat.le_of_succ_le_succ hk),← hx]
      constructor
      · rintro ⟨hl,hr⟩
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hl
        · exact congrFun hr j
      · intro hh
        constructor
        · exact congrFun hh 0
        · exact funext fun j => congrFun hh j.succ

theorem ignore_zeros (hs : ∀ z ∈ rs.drop k, z = 0) (b : ℕ) :
    runCols rs b = runCols (rs.take k) b := by
  induction rs generalizing k b with
  | nil => simp
  | cons u us ih =>
    cases k with
    | zero =>
      simp only [List.drop_zero,List.mem_cons] at hs
      have hh := ih (k:=0) (by simpa using fun z hz => hs z (Or.inr hz)) (b >>> 1)
      rw [List.take_zero] at hh
      rw [run_eq,applyBits,← run_eq,hh,hs _ (Or.inl rfl),List.take_zero]
      simp [runCols]
    | succ k =>
      rw [run_eq,applyBits,← run_eq,ih (by simpa using hs : ∀ z ∈ us.drop k, z = 0),
        List.take_succ_cons,run_eq,run_eq,applyBits]

def leading (m k : ℕ) (rs : List ℕ) :=
  decide (k ≤ rs.length) && (rs.drop k).all (· == 0) && (zeroBlock m (rs.take k) []).test

theorem prefix_iff (hn : rs.length = n) (h : leading m k rs = true) (x : Vec n) :
    matrix m n rs x = 0 ↔ initial k x := by
  subst n
  simp only [leading,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hk,hs⟩,ht⟩ := h
  obtain ⟨b,rfl⟩ := (unpack_bijective rs.length).surjective x
  have he : (rs.take k).length = k := by rw [List.length_take,min_eq_left hk]
  have hv : matrix m k (rs.take k) (unpack k b.val) =
      unpack m (runCols (rs.take k) b.val) := by
    generalize rs.take k = ls at *
    subst k
    exact mul_eq _ _ _
  rw [initial_iff hk,mul_eq,ignore_zeros hs,← hv]
  constructor
  · intro hm
    obtain ⟨y,hy,_⟩ := (kernel (k := 0) he rfl ht _).mp hm
    rw [Subsingleton.elim y 0,map_zero] at hy
    exact hy.symm
  · intro hz
    rw [hz,map_zero]

#print axioms initial_iff
#print axioms prefix_iff

end Project

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
