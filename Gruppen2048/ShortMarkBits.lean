module
public import Gruppen2048.ShortMarkMask

/-! Elementare Fasern mit ungeradem Anteil. Direkte Prüfung der Bahnen auf den Bitvektoren. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open State Descent
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Γ X M : Type} [Group Γ] [MulAction Γ X] [AddCommGroup M]
  {f : ℕ → M} {q : M → X} {n a b c d : ℕ} {es : List (Elt × ℕ)}

def applyBits (n : ℕ) (e : Elt) (u : ℕ) := ((comb e.1 u 0).1 ^^^ e.2.1) % (2^n)

theorem low_val (hM : Model M n 0 f) (u : Vec) : valM n f (u.1 % 2^n,0) = valM n f u := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  have h2 := hM.two j hj (Nat.zero_le _)
  have t : ∀ b c d, (lift4 b c).val • f j = (lift4 b d).val • f j := by
    have h3 : 3 • f j = 1 • f j := by rw [succ_nsmul,two_smul,h2,zero_add,one_smul]
    have h4 : 2 • f j = 0 • f j := by rw [two_smul,h2,zero_smul]
    intro b c d
    cases b <;> cases c <;> cases d <;> first | rfl | exact h3 | exact h3.symm | exact h4 | exact h4.symm
  simp only [row,Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and]
  exact t _ _ _

def points (Γ : Type) [Group Γ] [MulAction Γ X] (hM : Model M n 0 f)
    (hq : Function.Injective q) : Calc Elt Γ X where
  mul := Descent.comp
  act := applyBits n
  rep := Aff n f q
  lab x := q (valM n f (x,0))
  dom x := x < 2^n
  inj x y hx hy he := by
    apply Nat.eq_of_testBit_eq
    intro L
    by_cases h : L < n
    · have h' := hM.inj _ _ (hq he) L (by omega)
      rwa [tb_lo h,tb_lo h] at h'
    · have hp := Nat.pow_le_pow_right two_pos (not_lt.mp h)
      rw [Nat.testBit_lt_two_pow (hx.trans_le hp),Nat.testBit_lt_two_pow (hy.trans_le hp)]
  rep_mul := Aff.comp hM
  rep_act := by
    intro e g he x _
    obtain ⟨θ,hl,hf,h⟩ := he
    refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _),?_⟩
    rw [h,lin_val hM θ hl hf,← valM_plus hM.four]
    exact congrArg q (low_val hM _).symm

def Slice (n : ℕ) (es : List (Elt × ℕ)) (a c : ℕ) : Prop :=
  ∀ (Γ X M : Type) [Group Γ] [MulAction Γ X] [AddCommGroup M] (f : ℕ → M) (hM : Model M n 0 f)
    (q : M → X) (hq : Function.Injective q) (gs : List (Γ × ℕ)),
    Reps (points Γ hM hq) es gs → Prim gs → Part (points Γ hM hq) (cl (gs.map Prod.fst)) a c

theorem sliced (l : List ℕ) (h : batch (2^n) (applyBits n) es l = some a) : Slice n es a l.length := by
  intro Γ X M _ _ _ f hM q hq gs hr hp
  exact batch_ok hr hp (n := 2^n) (fun _ h => h) l a h

theorem Slice.join (ha : Slice n es a c) (hb : Slice n es b d) (he : a &&& b = 0) :
    Slice n es (a ||| b) (c+d) := by
  intro Γ X M _ _ _ f hM q hq gs hr hp
  exact (ha Γ X M f hM q hq gs hr hp).merge (hb Γ X M f hM q hq gs hr hp) he

theorem Slice.done (ha : Slice n es a c) (he : a = 2^(2^n)-1) (hM : Model M n 0 f)
    (hq : Function.Injective q) (gs : List (Γ × ℕ)) (hr : Reps (points Γ hM hq) es gs) (hp : Prim gs) :
    Cnt (cl (gs.map Prod.fst)) (Set.range q) c := by
  have H := (ha Γ X M f hM q hq gs hr hp).cnt
  have eq : markedSet (points Γ hM hq) a = Set.range q := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨i,_,rfl⟩; exact ⟨_,rfl⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨u,rfl⟩ := hM.surj x
      exact ⟨u.1%2^n,by rw [he,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _),congrArg q (low_val hM u)⟩
  rwa [eq] at H

#print axioms Slice.done
end Gruppen2048.Fifth.ShortMark
