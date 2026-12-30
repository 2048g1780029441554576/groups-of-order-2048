module
public import Gruppen2048.FlatVTreePilot

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Fast
open L LastPair ThirdSingle
variable {i : Index} {t : Triple i.N}

def oddHom (i : Index) := bitHom (Index.odd (i:=i)) (o1 i.old) Index.odd_mulN

theorem oddFit (h : Valid t) : t.Fits (oddHom i) 1 1 1 := by
  have hh (a) (ha : a ∈ rows t) : oddHom i a = 1 := bits_false.mpr (h.phi _ ha)
  have st {s : Step i.N} (hs : Mild s) (hq : s.q ∈ rows t) : Stamp (oddHom i) 1 s := by
    refine ⟨by rw [one_mul,hh _ hq],fun x => ?_⟩
    rw [one_mul,mul_one]
    exact congrArg (fun b => Multiplicative.ofAdd (fi b)) (hs.odd x).symm
  refine ⟨st h.r (by simp [rows]),st h.s (by simp [rows]),st h.t (by simp [rows]),?_,?_,?_⟩
  all_goals rw [hh _ (by simp [rows]),commutatorElement_one_left]

def lowOdd (t : Triple i.N) (x : t.M) := Index.odd x.low.low.low

theorem lowOdd_eq (h : Valid t) (x : t.M) : testSign ((oddFit h).hom x) = lowOdd t x := by
  change testSign (oddHom i x.low.low.low * (if x.low.low.flag then 1 else 1) *
    (if x.low.flag then 1 else 1) * (if x.flag then 1 else 1)) = _
  simp only [ite_self,mul_one]
  exact signed _

theorem lowOdd_mul (h : Valid t) (x y : t.M) :
    lowOdd t (x*y) = (lowOdd t x ^^ lowOdd t y) := by
  simp only [← lowOdd_eq h,map_mul,test_mul]

def chooseVec (x : Bits) (b : Bool) := if b then x else Bits.O
def indep (x y z : Bits) :=
  ∀ l m n : Bool, Bits.add (Bits.add (chooseVec x l) (chooseVec y m)) (chooseVec z n) = Bits.O →
    l = false ∧ m = false ∧ n = false

instance (x y z) : Decidable (indep x y z) := by unfold indep;infer_instance

theorem free (h : Valid t) (a x y z : t.M)
    (ha : lowOdd t a = true) (hx : lowOdd t x = false) (hy : lowOdd t y = false)
    (hz : lowOdd t z = false) (hi : indep (vec t x) (vec t y) (vec t z)) : Free a x y z := by
  intro s l m n he
  have hh : lowOdd t ((if s then a else 1) * tailWord x y z l m n) = false := by
    rw [← lowOdd_eq h,show (oddFit h).hom _ = 1 from char_kills _ he]
    rfl
  have ho : lowOdd t 1 = false := o1 _
  simp only [tailWord,lowOdd_mul h,apply_ite (lowOdd t),ha,hx,hy,hz,ho,ite_self,Bool.xor_false] at hh
  have hs : s = false := by cases s; rfl;contradiction
  subst s
  simp only [Bool.false_eq_true,↓reduceIte,one_mul] at he
  have hu := Bits.pr_phi he
  simp only [tailWord,Bits.pr_mul,apply_ite (Bits.proj t),Bits.pr_phi (one_mem _)] at hu
  simp only [vec_proj] at hu
  exact ⟨rfl,hi l m n hu⟩

end Fast
end Gruppen2048.Flat.V
