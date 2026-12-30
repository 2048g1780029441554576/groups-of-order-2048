module
public import Gruppen2048.ShortMarkPoint

/-! Getrennte Bahnen mit bitweiser Vereinigung und Abdeckungsprüfung. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open State Descent
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Γ E Y : Type} [Group Γ] [MulAction Γ Y]
  {a b c d n : ℕ} {es : List (E × ℕ)} {gs : List (Γ × ℕ)}

def mask : List ℕ → ℕ
  | [] => 0
  | i::l => 2^i ||| mask l

theorem mask_mem (i : ℕ) (l : List ℕ) : (mask l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons j l ih => rw [mask,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons,Nat.testBit_two_pow]; simp only [decide_eq_true_eq]; tauto

def batch (n : ℕ) (act : E → ℕ → ℕ) (es : List (E × ℕ)) : List ℕ → Option ℕ
  | [] => some 0
  | y::l => match batch n act es l with
    | none => none
    | some b =>
      let a := mask (explore act y es)
      bif Nat.blt y n && Nat.beq (a &&& b) 0 then some (a ||| b) else none

def markedSet (C : Calc E Γ Y) (a : ℕ) : Set Y := {z | ∃ i, a.testBit i = true ∧ C.lab i = z}

structure Part (C : Calc E Γ Y) (H : Subgroup Γ) (a c : ℕ) : Prop where
  dom : ∀ i, a.testBit i = true → C.dom i
  stable : ∀ g ∈ H, ∀ x ∈ markedSet C a, g • x ∈ markedSet C a
  cnt : Cnt H (markedSet C a) c

variable {C : Calc E Γ Y} {H : Subgroup Γ}
theorem Part.merge (ha : Part C H a c) (hb : Part C H b d) (he : a &&& b = 0) :
    Part C H (a ||| b) (c+d) := by
  have hu (x : Y) : x ∈ markedSet C (a ||| b) ↔ x ∈ markedSet C a ∨ x ∈ markedSet C b := by
    simp only [markedSet,Set.mem_setOf,Nat.testBit_or,Bool.or_eq_true,or_and_right,exists_or]
  refine ⟨?_,?_,ha.cnt.union hb.cnt hu ?_ ha.stable⟩
  · intro i hi
    rw [Nat.testBit_or,Bool.or_eq_true] at hi
    exact hi.elim (ha.dom i) (hb.dom i)
  · intro g hg x hx
    exact (hu _).mpr (((hu x).mp hx).imp (ha.stable g hg x) (hb.stable g hg x))
  · rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,h⟩
    obtain rfl := C.inj j i (hb.dom j hj) (ha.dom i hi) h
    have := congrArg (fun u => u.testBit j) he
    simp [Nat.testBit_and,hi,hj] at this

theorem part_one (hr : Reps C es gs) (hp : Prim gs) (y : ℕ) (hy : C.dom y) :
    Part C (cl (gs.map Prod.fst)) (mask (explore C.act y es)) 1 := by
  obtain ⟨hd,he⟩ := explore_ok C y hy es gs hr hp
  have e (z : Y) : z ∈ markedSet C (mask (explore C.act y es)) ↔
      ∃ g ∈ cl (gs.map Prod.fst), g • C.lab y = z := by
    simp only [markedSet,Set.mem_setOf,mask_mem,he]
  refine ⟨fun i hi => hd _ ((mask_mem _ _).mp hi),?_,?_⟩
  · intro g hg x hx
    obtain ⟨k,hk,rfl⟩ := (e _).mp hx
    exact (e _).mpr ⟨g*k,mul_mem hg hk,mul_smul _ _ _⟩
  · refine ⟨[C.lab y],rfl,?_,by simp,?_⟩
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact (e _).mpr ⟨1,one_mem _,one_smul _ _⟩
    · exact fun x hx => ⟨_,List.mem_singleton_self _,(e _).mp hx⟩

theorem batch_ok (hr : Reps C es gs) (hp : Prim gs) (hd : ∀ j < n, C.dom j) :
    ∀ l a, batch n C.act es l = some a → Part C (cl (gs.map Prod.fst)) a l.length
  | [],a,h => by
    obtain rfl := Option.some.inj h
    have e : markedSet C 0 = ∅ := by ext; simp [markedSet]
    refine ⟨by simp,by simp [e],?_⟩
    rw [e]
    exact ⟨[],rfl,by simp,by simp,by simp⟩
  | y::l,a,h => by
    rw [batch] at h
    split at h
    · contradiction
    rename_i b hb
    dsimp only at h
    cases h' : (Nat.blt y n && Nat.beq (mask (explore C.act y es) &&& b) 0) with
    | false => rw [h'] at h; contradiction
    | true =>
      rw [h',Bool.cond_true] at h
      obtain ⟨hy,he⟩ := Bool.and_eq_true _ _ |>.mp h'
      obtain rfl := Option.some.inj h
      rw [List.length_cons,add_comm]
      exact (part_one hr hp y (hd _ (Nat.blt_eq.mp hy))).merge (batch_ok hr hp hd l b hb)
        (Nat.beq_eq.mp he)

#print axioms batch_ok
end Gruppen2048.Fifth.ShortMark
