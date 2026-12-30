module
public import Gruppen2048.ShortNextFormsAudit
public import Gruppen2048.FifthLayer

/-! Jeder zulässige Modul liefert einen der siebenstelligen Parameter.
Die ersten drei Generatoren beschreiben die gesamte Wirkung. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextForms
open Ext LastPair ThirdSingle Chain
open scoped commutatorElement
set_option maxHeartbeats 4200000
set_option maxRecDepth 65536

variable {A Q : Type} [AddCommGroup A] [Group Q] {φ : Q →* AddAut A}
variable {μ ν : A →+ ZMod 2} {xs : List Q}

structure Model (φ : Q →* AddAut A) (μ ν : A →+ ZMod 2) where
  T : ShortNextRank.Flags φ μ ν
  z : ZMod 2 →+ A
  inj : Function.Injective z
  ker : ∀ a, μ a = 0 ∧ ν a = 0 ↔ ∃ b, z b = a
  s : Bool
  sq : ∀ a, a+a = z (bit s (μ a))

def delta (φ : Q →* AddAut A) (x : Q) : A →+ A :=
  (φ x).toAddMonoidHom - AddMonoidHom.id A

theorem delta_eq (x : Q) (a : A) : delta φ x a = φ x a - a := rfl

theorem Model.move (M : Model φ μ ν) (x : Q) (a : A) :
    μ (delta φ x a) = 0 ∧ ν (delta φ x a) = 0 := by
  rw [delta_eq,map_sub,map_sub,M.T.first x a,M.T.second x a,sub_self,sub_self]
  exact ⟨rfl,rfl⟩

theorem Model.still (M : Model φ μ ν) (x y : Q) (a : A) :
    φ x (φ y a - a) = φ y a - a := (M.T.fix _ (M.move y a).1 (M.move y a).2).2 x

theorem Model.trivial (M : Model φ μ ν) : series Q 1 ≤ φ.ker := by
  refine (series_rest φ.ker 0).mpr ?_
  intro x _
  rw [mem_rest]
  constructor
  · rw [MonoidHom.mem_ker,map_pow,pow_two]
    ext a
    change φ x (φ x a) = a
    have e := M.still x x a
    rw [map_sub] at e
    have d := (M.T.fix _ (M.move x a).1 (M.move x a).2).1
    rw [delta_eq] at d
    calc
      φ x (φ x a) = φ x (φ x a) - φ x a + φ x a := by abel
      _ = a := by rw [e]; exact (sub_eq_zero.mp (by convert d using 1; abel))
  · intro y
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    ext a
    change φ y (φ x a) = φ x (φ y a)
    have h := M.still y x a
    have g := M.still x y a
    rw [map_sub] at h g
    rw [sub_eq_iff_eq_add.mp h,sub_eq_iff_eq_add.mp g]
    abel

theorem Model.coefficients (M : Model φ μ ν) (x : Q) :
    ∃ b c : Bool, ∀ a, delta φ x a = M.z (bit b (μ a) + bit c (ν a)) := by
  obtain ⟨u,hu,hu'⟩ := M.T.onto 1 0
  obtain ⟨v,hv,hv'⟩ := M.T.onto 0 1
  obtain ⟨p,hp⟩ := (M.ker _).mp (M.move x u)
  obtain ⟨q,hq⟩ := (M.ker _).mp (M.move x v)
  have scalar (w : ZMod 2) : ∀ a : ZMod 2,
      a.val • w = bit (decide (w ≠ 0)) a := by revert w; decide +kernel
  have act (a : ZMod 2) : a.val • (1 : ZMod 2) = a := by revert a; decide +kernel
  refine ⟨decide (p ≠ 0),decide (q ≠ 0),fun a => ?_⟩
  let b := (μ a).val • u + (ν a).val • v
  have h : μ (a-b) = 0 := by
    simp only [b,map_sub,map_add,map_nsmul,hu,hv,smul_zero,act,add_zero,sub_self]
  have k : ν (a-b) = 0 := by
    simp only [b,map_sub,map_add,map_nsmul,hu',hv',smul_zero,act,zero_add,sub_self]
  have e : delta φ x (a-b) = 0 := by rw [delta_eq,(M.T.fix _ h k).2 x,sub_self]
  rw [map_sub,sub_eq_zero] at e
  rw [e,← scalar p,← scalar q]
  simp only [b,map_add,map_nsmul,hp,hq]

def step (φ : Q →* AddAut A) (xs : List Q) (k : ℕ) : A →+ A :=
  if k < 3 then delta φ (xs.getD k 1) else 0

def Model.op (M : Model φ μ ν) (xs : List Q) : Sym.Op A where
  o := step φ xs
  sq := by
    intro i j a
    simp only [step]
    split <;> split <;> simp [delta_eq,M.still]
  two := by
    intro i a
    rw [step]
    split
    · exact (M.T.fix _ (M.move _ _).1 (M.move _ _).2).1
    · simp
  four := by
    intro a
    have h := (M.ker (a+a)).mpr ⟨_,(M.sq a).symm⟩
    rw [show (4:ℕ) = 2*2 from rfl,mul_smul,two_nsmul,two_nsmul]
    exact (M.T.fix _ h.1 h.2).1

def switches : List ℕ := [0,1,2,4,4,4,4,4]

theorem Model.flags (M : Model φ μ ν) (h1 : series Q 1 = lastGens xs 3) :
    Sym.Flags (M.op xs) φ xs switches := by
  intro i hi hg a
  by_cases hk : i < 3
  · have hs : switches[i] = i := by
      interval_cases i <;> rfl
    rw [hs,Sym.actA,ite_eq_left (by omega),AddMonoidHom.add_apply]
    change φ xs[i] a = a + step φ xs i a
    rw [step,ite_eq_left hk,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,delta_eq]
    abel
  · have h8 : i < 8 := hg
    have hm : xs[i] ∈ series Q 1 := by
      rw [h1,lastGens]
      apply Subgroup.subset_closure
      change xs[i] ∈ xs.drop 3
      rw [List.mem_drop_iff_getElem]
      refine ⟨i-3,by omega,?_⟩
      simp only [Nat.add_sub_of_le (show 3 ≤ i by omega)]
    have he := MonoidHom.mem_ker.mp (M.trivial hm)
    rw [he]
    have h3 : 3 ≤ i := by omega
    interval_cases i <;> rfl

#print axioms Model.flags
#print axioms Model.coefficients
end Gruppen2048.Fifth.ShortNextForms
