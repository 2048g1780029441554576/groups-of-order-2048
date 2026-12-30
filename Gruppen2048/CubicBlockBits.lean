module

public import Gruppen2048.CubicFlatten
public import Gruppen2048.CubicSlackSpan
public import Gruppen2048.CubicUnpack
public import Gruppen2048.CubicImageDiff

/-! Die beiden Verschiebungsregeln aus KernBridge gelten auch für
den um eine Auswertung erweiterten Gleichungsoperator. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k m : ℕ}

theorem shift_block {x : ℕ} (hx : x < 2 ^ m) (i j : Fin k) (z : Fin m) :
    unpack (k*m) (x <<< (i.val*m)) (finProdFinEquiv (j,z)) =
      if i = j then unpack m x z else 0 := by
  rw [unpack, Nat.testBit_shiftLeft, finProdFinEquiv_apply_val]
  dsimp only
  rw [mul_comm m j.val]
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hi := Nat.mul_le_mul_right m h
    rw [Nat.succ_mul] at hi
    have hu : m ≤ z.val + j.val*m - i.val*m := by omega
    have hbit := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hu))
    rw [hbit, Bool.and_false, ite_eq_right (show i ≠ j from fun he => h.ne (congrArg Fin.val he))]
    rfl
  · have he : i = j := Fin.ext h
    subst j
    rw [Nat.add_sub_cancel, decide_eq_true (by omega), Bool.true_and, ite_eq_left rfl]
    rfl
  · have hi := Nat.mul_le_mul_right m h
    rw [Nat.succ_mul] at hi
    have hn : ¬ z.val + j.val*m ≥ i.val*m := by omega
    rw [decide_eq_false hn, Bool.false_and,
      ite_eq_right (show i ≠ j from fun he => h.ne (congrArg Fin.val he.symm))]
    rfl

theorem shift_spread {x : ℕ} (u : Vec k)
    (hx : ∀ (j : Fin k) (z : Fin m),
      unpack (k*m) x (finProdFinEquiv (j,z)) = if z.val = 0 then u j else 0)
    (p : Fin m) (j : Fin k) (z : Fin m) :
    unpack (k*m) (x <<< p.val) (finProdFinEquiv (j,z)) = if p = z then u j else 0 := by
  let w := finProdFinEquiv (j,z)
  have hw : w.val = z.val + m*j.val := finProdFinEquiv_apply_val _
  change (if (x <<< p.val).testBit w.val then (1 : F) else 0) = _
  rw [Nat.testBit_shiftLeft]
  by_cases h : w.val ≥ p.val
  · rw [decide_eq_true h, Bool.true_and]
    let r : Fin (k*m) := ⟨w.val - p.val, lt_of_le_of_lt (Nat.sub_le _ _) w.isLt⟩
    change unpack (k*m) x r = _
    obtain ⟨⟨j',z'⟩, hpos⟩ := finProdFinEquiv.surjective r
    have hv : z'.val + m * j'.val = w.val - p.val :=
      (finProdFinEquiv_apply_val _).symm.trans (congrArg Fin.val hpos)
    rw [← hpos, hx]
    by_cases hz : z'.val = 0
    · have he : finProdFinEquiv (j',p) = finProdFinEquiv (j,z) := by
        apply Fin.ext
        rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
        dsimp only
        omega
      obtain ⟨hj,hp⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
      rw [ite_eq_left hz, ite_eq_left hp, hj]
    · have hp : p ≠ z := by
        intro he
        let z0 : Fin m := ⟨0,Nat.zero_lt_of_lt p.isLt⟩
        have h0 : finProdFinEquiv (j,z0) = r := by
          apply Fin.ext
          rw [finProdFinEquiv_apply_val]
          change 0 + m*j.val = w.val - p.val
          rw [he, hw, Nat.add_sub_cancel_left, zero_add]
        have heq := (Prod.mk.inj (finProdFinEquiv.injective (hpos.trans h0.symm))).2
        exact hz (congrArg Fin.val heq)
      rw [ite_eq_right hz, ite_eq_right hp]
  · have hp : p ≠ z := by
      intro he
      simp only [he, hw] at h
      omega
    rw [decide_eq_false h, Bool.false_and, ite_eq_right hp]
    rfl


def sourceWord (k m : ℕ) (as : List ℕ) (x i : ℕ) : ℕ :=
  spread m (k+1) (pack (fun c => c.testBit i) (x :: as))

def rawWord (m : ℕ) (fs : List ℕ) (i p t : ℕ) : ℕ :=
  (fs[p]! <<< ((i+1)*m)) ^^^ (t <<< p)

def rawWords (m k : ℕ) (fs as : List ℕ) (x : ℕ) : List ℕ :=
  (List.range k).flatMap fun i =>
    let t := sourceWord k m as x i
    (List.range m).map fun p => rawWord m fs i p t

def slots (m k : ℕ) (us : List ℕ) : List ℕ :=
  (List.range k).flatMap fun i => us.map fun a => a <<< ((i+1)*m)

def words (m k : ℕ) (fs us ws as : List ℕ) (x : ℕ) : List ℕ :=
  (ws ++ slots m k us) ++ rawWords m k fs as x

def Represents (C : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V) (fs : List ℕ) : Prop :=
  fs.length = m ∧ (∀ x ∈ fs, x < 2 ^ m) ∧
  ∀ p : Fin m, C (f (C.symm (unit p))) = unpack m fs[p.val]!

def vectors (C : V ≃ₗ[F] Vec m) (xs : List ℕ) : Set V :=
  {v | ∃ x ∈ xs, C v = unpack m x}

def values (n : ℕ) (xs : List ℕ) : Set (Vec n) :=
  {v | ∃ x ∈ xs, unpack n x = v}

end Gruppen2048.Binary.Third.Pairing
