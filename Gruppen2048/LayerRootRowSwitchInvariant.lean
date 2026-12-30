module

public import Gruppen2048.LayerSwitchCatalog

/-! Transport of fixed points between different frames, and conjugacy
invariance after summing over the rooms of a fixed mark. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Motion

open Third Third.Wide Orb Switch
open scoped Classical

variable {d e h k : ℕ} {a b : Frame d e h k} {P R S : First d}
  {s : Family d e} {m : Switch.Mark s}

theorem point_out (x : Fibre a) : point x.out = x := Quotient.out_eq x

theorem carry (hp : Link a b P) (x : Fibre a) :
    ∃! y : Fibre b, Step x.out.val y.out.val P := by
  have hh : Link (base x.out.val) b P := by rw [x.out.property]; exact hp
  obtain ⟨q,hq,hs⟩ := hh.lift
  let t : Raw b := ⟨q,hq⟩
  have ht : Step q (point t).out.val 1 :=
    (point_eq t _).mp (point_out (point t)).symm
  refine ⟨point t,by simpa only [one_mul] using hs.trans ht,?_⟩
  intro y hy
  exact (point_out y).symm.trans ((point_eq _ t).mpr
    (by simpa only [mul_inv_cancel] using hy.symm.trans hs))

noncomputable def across (hp : Link a b P) : Fibre a ≃ Fibre b where
  toFun x := (carry hp x).choose
  invFun y := (carry hp.symm y).choose
  left_inv x := (carry hp.symm _).unique (carry hp.symm _).choose_spec.1
    (carry hp x).choose_spec.1.symm
  right_inv y := (carry hp _).unique (carry hp _).choose_spec.1
    (by simpa only [inv_inv] using (carry hp.symm y).choose_spec.1.symm)

theorem fixed_iff (hp : Link a b P) {r : stab a} {t : stab b}
    (he : t.val * P = P * r.val) (x : Fibre a) :
    r • x = x ↔ t • across hp x = across hp x := by
  have hf : Step x.out.val (across hp x).out.val P := (carry hp x).choose_spec.1
  have step {u : Frame d e h k} (g : stab u) (y : Fibre u) :
      g • y = y ↔ Step y.out.val y.out.val g.val := by
    rw [← smul_iff,point_out]
  rw [step,step]
  constructor
  · intro hx
    have hh := hf.symm.trans (hx.trans hf)
    rwa [← he,mul_inv_cancel_right] at hh
  · intro hy
    have hh := (hf.trans hy).trans hf.symm
    rwa [he,inv_mul_cancel_left] at hh

theorem counts (hp : Link a b P) (he : S * P = P * R) :
    Tall.counts a R = Tall.counts b S := by
  have iff : R ∈ stab a ↔ S ∈ stab b := by
    change Link a a R ↔ Link b b S
    constructor
    · intro hr
      have hh := hp.symm.trans (hr.trans hp)
      rwa [← he,mul_inv_cancel_right] at hh
    · intro hs
      have hh := (hp.trans hs).trans hp.symm
      rwa [he,inv_mul_cancel_left] at hh
  by_cases hr : R ∈ stab a
  · have hs := iff.mp hr
    rw [Tall.counts,Tall.counts,dite_eq_left hr,dite_eq_left hs]
    apply Nat.card_congr
    exact (across hp).subtypeEquiv (fun x =>
      fixed_iff hp (r := ⟨R,hr⟩) (t := ⟨S,hs⟩) he x)
  · simp [Tall.counts,hr,mt iff.mpr hr]

def center (m : Switch.Mark s) : Rooms m (Module.finrank F m.val.core) :=
  ⟨⟨m.val.core,rfl⟩,le_rfl⟩

def group (m : Switch.Mark s) : Subgroup (First d) where
  carrier := {P | Switch.Mark.carries m m P}
  one_mem' := ⟨1,fun _ => rfl,rfl⟩
  mul_mem' := by
    intro P Q hp hq
    obtain ⟨V,hv,_⟩ := Switch.Mark.pullback (m := m) (n := m) hp (center m)
    obtain ⟨U,hu,_⟩ := Switch.Mark.pullback (m := m) (n := m) hq V
    exact Switch.Mark.of_link (hu.trans hv)
  inv_mem' := by
    intro P hp
    obtain ⟨V,hv,_⟩ := Switch.Mark.pullback (m := m) (n := m) hp (center m)
    exact Switch.Mark.of_link hv.symm

instance finite_group (m : Switch.Mark s) : Finite (group m) := Switch.Mark.finite_H m

noncomputable def reindex (hp : P ∈ group m) : Rooms m h ≃ Rooms m h where
  toFun U := (Switch.Mark.pullback hp U).choose
  invFun V := (Switch.Mark.pullback ((group m).inv_mem hp) V).choose
  left_inv U := (Switch.Mark.pullback ((group m).inv_mem hp) _).unique
    (Switch.Mark.pullback ((group m).inv_mem hp) _).choose_spec.1
    (Switch.Mark.pullback hp U).choose_spec.1.symm
  right_inv V := (Switch.Mark.pullback hp _).unique (Switch.Mark.pullback hp _).choose_spec.1
    (by simpa only [inv_inv] using
      (Switch.Mark.pullback ((group m).inv_mem hp) V).choose_spec.1.symm)

noncomputable def amount (m : Switch.Mark s) (h : ℕ) (P : First d) :=
  let := Fintype.ofFinite (Rooms m h)
  ∑ U : Rooms m h, Tall.counts (m.frame U) P

theorem invariant (m : Switch.Mark s) (h : ℕ) : Invariant (group m) (amount m h) := by
  intro S R P hp he
  let := Fintype.ofFinite (Rooms m h)
  exact Fintype.sum_equiv (reindex hp) _ _ (fun U : Rooms m h =>
    (counts (Switch.Mark.pullback hp U).choose_spec.1 he).symm)

theorem weighted (m : Switch.Mark s) (h : ℕ) {ls : List Line}
    (hv : ValidRows (group m) ls) :
    m.points h = (ls.map (value (amount m h))).sum :=
  hv.sum _ (invariant m h)

#print axioms across
#print axioms counts
#print axioms invariant
#print axioms weighted

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Motion
