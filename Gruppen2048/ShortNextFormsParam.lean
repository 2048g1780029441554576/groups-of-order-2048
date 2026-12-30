module
public import Gruppen2048.ShortNextFormsAction

/-! Die sieben Bits und die beiden möglichen Kerne der Ordnung acht. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextForms
open Ext LastPair ThirdSingle Chain
set_option maxHeartbeats 4200000
set_option maxRecDepth 65536

variable {A Q : Type} [AddCommGroup A] [Group Q] {φ : Q →* AddAut A}
variable {μ ν : A →+ ZMod 2} {xs : List Q}

theorem parameter_pos {O : Sym.Op A} {i : ℕ} (T : ShortNextRank.Flags φ μ ν)
    (D : Data O μ ν i) (hφ : Sym.Flags O φ xs switches)
    (hl : xs.length = 8) (ht : Subgroup.closure {x | x ∈ xs} = ⊤) : 1 ≤ i := by
  by_contra hn
  have hi : i = 0 := by omega
  subst i
  have hsq (a : A) : a+a = 0 := by rw [D.sq]; simp [bit]
  have ho (k : ℕ) (hk : k < 4) (a : A) : O.o k a = 0 := by
    by_cases h : k < 3
    · rw [D.mov k h]; simp [bit]
    · rw [show k = 3 by omega,D.last]
  have all : ⊤ ≤ φ.ker := by
    rw [← ht]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem (show x ∈ xs from hx)
    have hg : j < switches.length := by rw [hl] at hj; exact hj
    rw [SetLike.mem_coe,MonoidHom.mem_ker]
    ext a
    rw [hφ j hj hg,Sym.actA]
    split
    · rename_i h
      rw [AddMonoidHom.add_apply,ho _ h,add_zero]
      rfl
    · rfl
  have bad : D.z 1 ≠ 0 := fun h => one_ne_zero (D.inj (h.trans (map_zero _).symm))
  rcases T.gen _ (D.z₁ 1) (D.z₂ 1) with ⟨a,ha⟩ | ⟨x,a,ha⟩
  · exact bad (ha.trans (hsq _))
  · have h : φ x = 1 := all (Subgroup.mem_top x)
    rw [h] at ha
    exact bad (ha.trans (sub_self a))

theorem Model.parameters (M : Model φ μ ν) (h1 : series Q 1 = lastGens xs 3)
    (hl : xs.length = 8) (ht : Subgroup.closure {x | x ∈ xs} = ⊤) :
    ∃ i, 1 ≤ i ∧ i < 128 ∧ Nonempty (Data (M.op xs) μ ν i) := by
  obtain ⟨a,p,h0⟩ := M.coefficients (xs.getD 0 1)
  obtain ⟨b,q,hb⟩ := M.coefficients (xs.getD 1 1)
  obtain ⟨c,r,hc⟩ := M.coefficients (xs.getD 2 1)
  let i := bits [p,q,r,a,b,c,M.s]
  have h : i < 128 := by
    have e : ∀ p q r a b c s : Bool, bits [p,q,r,a,b,c,s] < 128 := by decide +kernel
    exact e _ _ _ _ _ _ _
  have ker (v : ZMod 2) : μ (M.z v) = 0 ∧ ν (M.z v) = 0 := (M.ker _).mpr ⟨v,rfl⟩
  have hd : Nonempty (Data (M.op xs) μ ν i) := by
    refine ⟨⟨M.z,M.inj,fun v => (ker v).1,fun v => (ker v).2,?_,?_,?_⟩⟩
    · intro v
      rw [M.sq,show i.testBit 6 = M.s from bits_test _ _]
    · intro k hk v
      change step φ xs k v = _
      rw [step,ite_eq_left hk]
      simp only [i,bits_test]
      interval_cases k
      · exact h0 v
      · exact hb v
      · exact hc v
    · intro v
      change step φ xs 3 v = _
      simp [step]
  obtain ⟨d⟩ := hd
  exact ⟨i,parameter_pos M.T d (M.flags h1) hl ht,h,⟨d⟩⟩

def cyclicLast : ZMod 2 →+ K := (AddMonoidHom.inl _ _).comp dbl

def cyclic {ρ : Q →* AddAut K} (h : Switched ρ) : Model ρ (fun3 0) (fun3 1) where
  T := ShortNextRank.cyclic_flags
    (by intro x a; obtain ⟨g,hg⟩ := h x; rw [hg,fun3_act])
    (by intro x a; obtain ⟨g,hg⟩ := h x; rw [hg,fun3_act])
  z := cyclicLast
  inj := by
    intro a b
    have : ∀ a b, cyclicLast a = cyclicLast b → a = b := by decide +kernel
    exact this a b
  ker := by decide +kernel
  s := true
  sq := by decide +kernel

open ShortNextRank in
def elementary {ρ : Q →* AddAut Elementary} (I : Inv ρ left) (J : Inv ρ right)
    (hm : ∃ x a, ρ x a ≠ a) : Model ρ left right where
  T := elementary_flags I J hm
  z := (AddMonoidHom.inr _ _).comp (AddMonoidHom.inr _ _)
  inj := by
    intro a b h
    exact congrArg (fun z : Elementary => z.2.2) h
  ker := by decide +kernel
  s := false
  sq := by decide +kernel

#print axioms Model.parameters
#print axioms cyclic
#print axioms elementary
end Gruppen2048.Fifth.ShortNextForms
