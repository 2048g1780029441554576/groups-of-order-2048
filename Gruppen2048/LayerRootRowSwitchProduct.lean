module

public import Gruppen2048.LayerRootRowSwitchProject

/-! Compare the given products with the packed vector polynomial by its output bits. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Project

open Third Third.Wide Switch Switch.Products Eval

variable {n : ℕ}

structure Formula where
  linear : ℕ
  terms : Terms
  deriving Inhabited

def Formula.output (q : Formula) (x : Vec n) := dot q.linear x + value x q.terms

def Formula.valid (q : Formula) (s : System) (a : ℕ) :=
  ((q.linear ^^^ Products.diag q.terms) == row s.cols a) &&
    (List.range s.cols.length).all (fun i =>
      ((Products.polar i q.terms) >>> (i+1)) == row (s.rows[i]?.getD []) a)

theorem upper (p q : ℕ → ℕ) (x : Vec n)
    (he : ∀ i : Fin n, p i.val >>> (i.val+1) = q i.val) :
    mixed p x = mixed (fun i => q i <<< (i+1)) x := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hh : i < j
  · have hl : i.val+1 ≤ j.val := hh
    simp only [← he i,unpack,Nat.testBit_shiftLeft,decide_eq_true hl,Bool.true_and,
      Nat.testBit_shiftRight,Nat.add_sub_of_le hl]
  · simp [hh]

theorem Formula.correct {s : System} {a : Fin s.width} {q : Formula} (h : q.valid s a.val = true)
    (x : Vec s.cols.length) : q.output x = eval s.width s.cols s.rows x a := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  rw [output,expand,← add_assoc,← dot_xor,h.1,project]
  exact congrArg (_ + ·) (upper (fun i => Products.polar i q.terms)
    (fun i => row (s.rows[i]?.getD []) a.val) x (fun i => h.2 _ i.isLt))

def consistent (qs : List Formula) (s : System) :=
  (qs.length == s.width) &&
    (List.range s.width).all (fun a => qs[a]!.valid s a)

def solve (qs : List Formula) (s : System) (x : Vec n) :=
  (∀ a : Fin s.width, qs[a.val]!.output x = unpack s.width s.b a) ∧
  ¬ (match s.extra with | none => False | some k => initial k x)

theorem algebra {qs : List Formula} {s : System} (ht : consistent qs s = true)
    (x : Vec s.cols.length) : solve qs s x ↔ s.eqn x ∧ ¬ s.excluded x := by
  have hh (i : Fin s.width) :
      qs[i.val]!.output x = eval s.width s.cols s.rows x i :=
    Formula.correct (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).2 _
      (List.mem_range.mpr i.isLt)) x
  simp only [solve,hh,System.eqn,System.excluded,funext_iff]
  cases s.extra <;> rfl

theorem scaled {qs : List Formula} {s : System} (ht : consistent qs s = true)
    (hn : n = s.cols.length) :
    s.solutions = 2^s.scale * Nat.card {x : Vec n // solve qs s x} := by
  subst n
  exact congrArg (_ * ·) (Nat.card_congr (Equiv.subtypeEquivRight
    (fun x => (algebra ht x).symm)))

def accepts (b : Switch.Block) (qs : List Formula) (s : System) (y : Vec b.cols.length) :=
  b.A y = unpack b.dim b.target ∧ ∀ x, b.point x = y → solve qs s x

theorem affine (b : Switch.Block) (qs : List Formula) (s : System) (hb : b.test = true) :
    Nat.card {x : Vec b.free.length // solve qs s x} = Nat.card {y // accepts b qs s y} := by
  let f : {x : Vec b.free.length // solve qs s x} → {y // accepts b qs s y} :=
    fun x => ⟨b.point x.val,Job.point_solves b hb _,fun z hz =>
      ((b.correct hb _).mp (Job.point_solves b hb x.val)).unique hz rfl ▸ x.property⟩
  apply Nat.card_congr
  apply Equiv.ofBijective f
  constructor
  · intro x z hh
    apply Subtype.ext
    have hu := (b.correct hb _).mp (Job.point_solves b hb z.val)
    exact hu.unique (congrArg Subtype.val hh) rfl
  · intro y
    obtain ⟨x,hx,_⟩ := (b.correct hb _).mp y.property.1
    exact ⟨⟨x,y.property.2 x hx⟩,Subtype.ext hx⟩

structure Work where
  lower : Switch.Block
  top : List Formula
  system : System

namespace Work

def ok (w : Work) :=
  w.lower.test && (w.lower.free.length == w.system.cols.length) && consistent w.top w.system

theorem amount {w : Work} (h : w.ok = true) :
    w.system.solutions = 2^w.system.scale *
      Nat.card {y // accepts w.lower w.top w.system y} := by
  simp only [ok,Bool.and_eq_true,beq_iff_eq] at h
  rw [← affine _ _ _ h.1.1]
  exact scaled h.2 h.1.2

theorem all {ws : List Work} (h : ws.all ok = true) :
    ∀ w ∈ ws, w.system.solutions = 2^w.system.scale *
      Nat.card {y // accepts w.lower w.top w.system y} :=
  fun _ hw => amount (List.all_eq_true.mp h _ hw)

end Work

#print axioms Formula.correct
#print axioms algebra
#print axioms affine
#print axioms Work.amount
#print axioms Work.all

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Project
