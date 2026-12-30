module

public import Gruppen2048.LayerLeaf
public import Gruppen2048.Bits

/-! Eine einzige Parametrisierung des linearen Systems auf X,p,z.
Die Spalten sind Binärzahlen, auch bei mehr als 64 Eingangsbits. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Switch

open Eval

def runCols : List ℕ → ℕ → ℕ :=
  List.rec (fun _ => 0) fun c _ ih x =>
    (if x.testBit 0 then c else 0) ^^^ ih (x >>> 1)

theorem run_eq (l : List ℕ) (x : ℕ) : runCols l x = applyBits l x := by
  induction l generalizing x with
  | nil => rfl
  | cons a t ih => rw [applyBits,← ih]; rfl

theorem mul_eq (m : ℕ) (l : List ℕ) (x : ℕ) :
    matrix m l.length l (unpack l.length x) = unpack m (runCols l x) := by
  rw [run_eq,unpack_applyBits (n:=l.length) rfl]
  change ∑ i : Fin l.length, unpack l.length x i • col m l i.val = _
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [col]

theorem rank_eq (m : ℕ) (l : List ℕ) (h : bounded m l = true) :
    Module.finrank F (LinearMap.range (matrix m l.length l)) = bitRank l := by
  rw [matrix_range]
  exact (bitRank_eq m l (by simpa only [bounded,List.all_eq_true,decide_eq_true_eq] using h)).symm

structure Block where
  dim : ℕ
  target : ℕ
  start : ℕ
  cols : List ℕ
  free : List ℕ

namespace Block
variable (b : Block)

def test : Bool :=
  bounded b.dim b.cols && bounded b.cols.length b.free &&
    (bitRank b.free == b.free.length) && (bitRank b.cols + b.free.length == b.cols.length) &&
    (runCols b.cols b.start == b.target) && b.free.all (fun v => runCols b.cols v == 0)

def A := matrix b.dim b.cols.length b.cols
def B := matrix b.cols.length b.free.length b.free

def point (x : Vec b.free.length) := unpack b.cols.length b.start + b.B x

def complete := ∀ y : Vec b.cols.length,
  b.A y = unpack b.dim b.target ↔ ∃! x : Vec b.free.length, b.point x = y

theorem correct (ok : b.test = true) : b.complete := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hi⟩,hr⟩,ho⟩,hv⟩ := ok
  have ra : Module.finrank F (LinearMap.range b.A) = bitRank b.cols := rank_eq _ _ ha
  have rb : Module.finrank F (LinearMap.range b.B) = b.free.length := (rank_eq _ _ hb).trans hi
  have ka := LinearMap.finrank_range_add_finrank_ker b.A
  have kb := LinearMap.finrank_range_add_finrank_ker b.B
  rw [ra,Module.finrank_fin_fun] at ka
  rw [rb,Module.finrank_fin_fun] at kb
  have hinj : Function.Injective b.B := by
    apply LinearMap.ker_eq_bot.mp
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_eq bot_le
    rw [finrank_bot]
    omega
  have hk : LinearMap.range b.B = LinearMap.ker b.A := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [rb]; omega)
    rw [B,matrix_range,span,Submodule.span_le]
    intro x hx
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hx
    change unpack b.cols.length v ∈ LinearMap.ker b.A
    rw [LinearMap.mem_ker,A,mul_eq,hv v hv',unpack_zero]
  have hs : b.A (unpack b.cols.length b.start) = unpack b.dim b.target := by rw [A,mul_eq,ho]
  intro y
  constructor
  · intro hy
    have hm : y - unpack b.cols.length b.start ∈ LinearMap.range b.B := by
      rw [hk,LinearMap.mem_ker,map_sub,hy,hs,sub_self]
    obtain ⟨x,hx⟩ := hm
    have he : b.point x = y := by rw [point,hx,add_sub_cancel]
    refine ⟨x,he,fun u hu => hinj ?_⟩
    exact add_left_cancel (hu.trans he.symm)
  · rintro ⟨x,rfl,_⟩
    have hm : b.B x ∈ LinearMap.ker b.A := hk ▸ (show b.B x ∈ LinearMap.range b.B from ⟨x,rfl⟩)
    rw [point,map_add,hs,LinearMap.mem_ker.mp hm,add_zero]

#print axioms correct
end Block
end Gruppen2048.Binary.Fourth.Layer.Switch
