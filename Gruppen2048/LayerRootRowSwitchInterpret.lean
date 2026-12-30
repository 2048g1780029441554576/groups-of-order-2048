module

public import Gruppen2048.LayerRootRowSwitchRank
public import Gruppen2048.CubicSupportEval

/-! Interpretation of a packed tensor and faithfulness on the bounded codes. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Pairing Third.Support Orb Switch Eval

variable {h : ℕ} (A : Datum 3 4 h)

def row (h z j : ℕ) := block h z j % 2^h

theorem row_block (h z j : ℕ) : unpack h (row h z j) = unpack h (block h z j) := by
  funext i
  simp only [unpack,row,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and]

def acts (h z : ℕ) := [row h z 0,row h z 1,row h z 2]

def interpret (z : ℕ) : Tensor A.s where
  t := inject A (unpack h (row h z 3))
  c := (inject A).comp (matrix h 3 (acts h z))

theorem c_bit (z : ℕ) (j : Fin 3) :
    (interpret A z).c (unit j) = inject A (unpack h (row h z j.val)) := by
  change inject A (∑ i : Fin 3, unit j i • col h (acts h z) i.val) = _
  simp [unit]
  fin_cases j <;> rfl

theorem ext {m n : Tensor A.s} (ht : m.t = n.t)
    (hc : ∀ i, m.c (unit i) = n.c (unit i)) : m = n := by
  have he : m.c = n.c := by
    apply lift_hom_ext
    intro i
    rw [← Interval.unit_single_id,hc]
  cases m
  cases n
  congr

variable {A} {r : Next A 1} {z : ℕ}

theorem matches_word (hl : layout h) (he : code A (member A r) = unpack (rays h).length z) :
    Tensor.ofNext A r = interpret A z := by
  apply ext A
  · rw [square hl he]
    simp only [interpret,row_block]
  · intro j
    rw [c_bit,row_block,action hl he]

theorem faithful (hh : 0 < h) {z y : ℕ} (hz : z < 2^(4*h)) (hy : y < 2^(4*h))
    (he : interpret A z = interpret A y) : z = y := by
  have hp (j : ℕ) (hj : j < 4) :
      unpack h (block h z j) = unpack h (block h y j) := by
    rw [← row_block,← row_block]
    apply injective A
    by_cases hj3 : j = 3
    · subst j
      exact congrArg Tensor.t he
    · let i : Fin 3 := ⟨j,by omega⟩
      exact (c_bit A z i).symm.trans ((congrArg (fun m => m.c (unit i)) he).trans (c_bit A y i))
  apply unpack_inj hz hy
  funext k
  let i : Fin h := ⟨k.val % h,Nat.mod_lt _ hh⟩
  let j := k.val / h
  have hk : k.val = j*h+i.val := by
    rw [Nat.mul_comm j h]
    exact (Nat.div_add_mod _ _).symm
  have hj : j < 4 := (Nat.div_lt_iff_lt_mul hh).mpr k.isLt
  rw [entry z j i k hk,entry y j i k hk,hp j hj]

theorem length (h : ℕ) : (rays h).length = 4*h := by
  simp [rays]
  omega

theorem listed {ws : List ℕ} (hs : Module.finrank F (solveSpace A.s) = h)
    (hc : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays h).length ws) ∧ Function.Injective (code A))
    (hl : layout h) (m : Tensor A.s) (hm : m.good) :
    ∃ i : Fin (2^ws.length), let z := runCols ws i.val
                            z ≠ 0 ∧ m = interpret A z ∧
                              Module.finrank F m.core = boundedRank h (blocks h z) := by
  obtain ⟨r,hr⟩ := (Tensor.occurs A m).mpr ⟨hm,by rw [row_full A hs]; exact le_top⟩
  subst m
  obtain ⟨i,hi⟩ := exhaustive (toWord hc r)
  refine ⟨i,?_,matches_word hl hi,rank hl hi⟩
  intro hz
  exact (toWord hc r).property.2 (by rw [hi,hz,unpack_zero])

#print axioms matches_word
#print axioms faithful
#print axioms listed

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
