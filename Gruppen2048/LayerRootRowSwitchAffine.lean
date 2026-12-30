module

public import Gruppen2048.LayerSwitchBlock
public import Gruppen2048.LayerSwitchProducts

/-! A joint certificate for the lower affine fibre and its upper equations. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

open Switch Switch.Products Eval

structure Job where
  lower : Switch.Block
  top : List Products.Check

namespace Job

def valid (a : Job) := a.lower.test && a.top.all (fun q => q.test a.lower.free.length)

variable {a : Job}

def accepts (a : Job) (y : Vec a.lower.cols.length) :=
  a.lower.A y = unpack a.lower.dim a.lower.target ∧
  ∀ x, a.lower.point x = y → ∀ q ∈ a.top, q.lhs x = 0

def reduced (a : Job) (x : Vec a.lower.free.length) := ∀ q ∈ a.top, q.rhs x = 0

theorem point_solves (b : Switch.Block) (h : b.test = true) (x : Vec b.free.length) :
    b.A (b.point x) = unpack b.dim b.target := by
  simp only [Switch.Block.test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have hk : LinearMap.range b.B ≤ LinearMap.ker b.A := by
    rw [Switch.Block.B,matrix_range,span,Submodule.span_le]
    intro y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    change unpack b.cols.length v ∈ LinearMap.ker b.A
    rw [LinearMap.mem_ker,Switch.Block.A,mul_eq,h.2 v hv,unpack_zero]
  have hx : b.B x ∈ LinearMap.ker b.A := hk ⟨x,rfl⟩
  rw [Switch.Block.point,map_add,LinearMap.mem_ker.mp hx,add_zero,Switch.Block.A,
    mul_eq,h.1.2]

theorem complete (h : a.valid = true) (y : Vec a.lower.cols.length) :
    a.accepts y ↔ ∃! x, a.lower.point x = y ∧ a.reduced x := by
  obtain ⟨hb,hq⟩ := Bool.and_eq_true_iff.mp h
  have he := Products.compare_all a.top hq
  constructor
  · intro hy
    obtain ⟨x,hx,hu⟩ := (a.lower.correct hb y).mp hy.1
    exact ⟨x,⟨hx,fun q hmem => (he q hmem x).symm.trans (hy.2 x hx q hmem)⟩,
      fun z hz => hu z hz.1⟩
  · rintro ⟨x,⟨hx,hr⟩,_⟩
    have hs := point_solves _ hb x
    rw [hx] at hs
    refine ⟨hs,?_⟩
    intro z hz q hmem
    have hzx := ((a.lower.correct hb y).mp hs).unique hz hx
    rw [hzx,he q hmem x,hr q hmem]

theorem card (h : a.valid = true) :
    Nat.card {y // a.accepts y} = Nat.card {x // a.reduced x} := by
  have hb := (Bool.and_eq_true_iff.mp h).1
  have eq (x : Vec a.lower.free.length) (hx : a.reduced x) :
      a.accepts (a.lower.point x) := by
    apply (complete h _).mpr
    have ht := (a.lower.correct hb _).mp (point_solves _ hb x)
    exact ⟨x,⟨rfl,hx⟩,fun z hz => ht.unique hz.1 rfl⟩
  let f : {x // a.reduced x} → {y // a.accepts y} :=
    fun x => ⟨a.lower.point x.val,eq _ x.property⟩
  have hi : Function.Injective f := by
    intro x z hh
    apply Subtype.ext
    have hu := (a.lower.correct hb _).mp (point_solves _ hb z.val)
    exact hu.unique (congrArg Subtype.val hh) rfl
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,⟨hx,hr⟩,_⟩ := (complete h _).mp y.property
    exact ⟨⟨x,hr⟩,Subtype.ext hx⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

theorem all {xs : List Job} (h : xs.all valid = true) :
    ∀ a ∈ xs, Nat.card {y // a.accepts y} = Nat.card {x // a.reduced x} :=
  fun _ ha => card (List.all_eq_true.mp h _ ha)

#print axioms complete
#print axioms card
#print axioms all

end Job
end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
