module

public import Gruppen2048.LayerRootRowSwitchPull

/-! Read a homogeneous restriction as a full basis for the new parameters. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Project

open Third Third.Pairing Third.Wide Switch Eval

variable {m n k : ℕ} {a b : Work} {rs cs : List ℕ}

def zeroBlock (m : ℕ) (rs cs : List ℕ) : Switch.Block := ⟨m,0,0,rs,cs⟩

theorem kernel (hn : rs.length = n) (hk : cs.length = k)
    (ht : (zeroBlock m rs cs).test = true) (y : Vec n) :
    matrix m n rs y = 0 ↔ ∃! x : Vec k, matrix n k cs x = y := by
  subst n k
  have hh := (zeroBlock m rs cs).correct ht y
  have hp (x : Vec cs.length) :
      (zeroBlock m rs cs).point x = matrix rs.length cs.length cs x := by
    change unpack rs.length 0 + matrix rs.length cs.length cs x = _
    rw [unpack_zero]
    exact zero_add _
  change matrix m rs.length rs y = unpack m 0 ↔
      ∃! x : Vec cs.length, (zeroBlock m rs cs).point x = y at hh
  rwa [unpack_zero,funext hp] at hh

abbrev Work.Free (a : Work) :=
  Vec a.system.scale × {x : Vec a.system.cols.length // solve a.top a.system x}

noncomputable def lowerEquiv (b : Switch.Block) (qs : List Formula) (s : System)
    (hb : b.test = true) (hn : b.free.length = n) :
    {x : Vec n // solve qs s x} ≃ {y // accepts b qs s y} := by
  subst n
  let f : {x : Vec b.free.length // solve qs s x} → {y // accepts b qs s y} :=
    fun x => ⟨b.point x.val,Job.point_solves b hb _,fun z hz =>
      ((b.correct hb _).mp (Job.point_solves b hb x.val)).unique hz rfl ▸ x.property⟩
  apply Equiv.ofBijective f
  apply (Nat.bijective_iff_injective_and_card f).mpr
  refine ⟨?_,affine _ _ _ hb⟩
  intro x z hh
  exact Subtype.ext (((b.correct hb _).mp (Job.point_solves b hb z.val)).unique
    (congrArg Subtype.val hh) rfl)

noncomputable def Work.freeEquiv (ha : a.ok = true) : a.Free ≃ a.Domain :=
  Equiv.prodCongr (Equiv.refl _) (lowerEquiv _ _ _ (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ha).1).1 (eq_of_beq (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ha).1).2))

def restriction (a b : Work) (m : ℕ) (rs cs : List ℕ) :=
  (rs.length == a.system.cols.length) && (cs.length == b.system.cols.length) &&
    (zeroBlock m rs cs).test && agrees a b cs

def condition (a : Work) (m : ℕ) (rs : List ℕ) (x : a.Free) :=
  matrix m a.system.cols.length rs x.2.val = 0

noncomputable def restrictFree (ha : a.ok = true) (hb : b.ok = true)
    (ht : restriction a b m rs cs = true) :
    b.Free ≃ {y : a.Free // condition a m rs y} := by
  simp only [restriction,Bool.and_eq_true,beq_iff_eq] at ht
  obtain ⟨⟨⟨hn,hk⟩,ht⟩,hc⟩ := ht
  have hs : a.system.scale = b.system.scale := by
    simp only [agrees,Bool.and_eq_true,beq_iff_eq] at hc
    exact hc.1.1.1.2
  let e : Vec b.system.scale ≃ Vec a.system.scale := Equiv.cast (congrArg Vec hs.symm)
  let f := matrix a.system.cols.length b.system.cols.length cs
  have hi (x) : matrix m a.system.cols.length rs (f x) = 0 := by
    apply (kernel hn hk ht _).mpr
    have hh := (kernel hn hk ht 0).mp (map_zero _)
    refine ⟨x,rfl,fun y hy => ?_⟩
    exact sub_eq_zero.mp (hh.unique (by rw [map_sub]; exact sub_eq_zero.mpr hy) (map_zero _))
  let g : b.Free → {y : a.Free // condition a m rs y} :=
    fun x => ⟨(e x.1,⟨f x.2.val,(pull_solve ha hb hc _).mp x.2.property⟩),hi _⟩
  apply Equiv.ofBijective g
  constructor
  · intro x z hh
    have he := congrArg Subtype.val hh
    exact Prod.ext (e.injective (congrArg Prod.fst he))
      (Subtype.ext (((kernel hn hk ht _).mp (hi z.2.val)).unique
        (congrArg (fun y : a.Free => y.2.val) he) rfl))
  · rintro ⟨⟨t,y,hy⟩,hz⟩
    obtain ⟨x,hx,_⟩ := (kernel hn hk ht y).mp hz
    refine ⟨(e.symm t,⟨x,(pull_solve ha hb hc x).mpr ?_⟩),?_⟩
    · rwa [hx]
    · exact Subtype.ext (Prod.ext (e.apply_symm_apply t) (Subtype.ext hx))

#print axioms kernel
#print axioms Work.freeEquiv
#print axioms restrictFree

end Project

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
