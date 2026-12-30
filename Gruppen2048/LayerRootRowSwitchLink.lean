module

public import Gruppen2048.LayerRootRowSwitchClasses
public import Gruppen2048.LayerRootRowSwitchPrice

/-! Reduction to the single comparison needed for each conjugacy class. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Pairing Third.Wide Third.Support Orb

variable {h : ℕ} {A : Datum 3 4 h} {ws : List ℕ} {gs : List Root.PQ}
  {xs : List Row} {ms : List Mark} {ps : List (Orb.Pack 3)} {s : Family 3 4}

def decode (p : ℕ) : Mat := [p%8,p/8%8,p/64%8]

def line (c : Class) : Line := (decode c.rep,c.weight)

def linkTest (x : Row) (p : Orb.Pack 3) (m : Mark) :=
  (x.key == m.key) && (x.rank == m.rank) && (x.order == m.order) &&
    (m.classes.map line == p.lines)

def linkAll (xs : List Row) (ps : List (Orb.Pack 3)) (ms : List Mark) :=
  (xs.length == ms.length) &&
    ((xs.zip ps).zip ms).all (fun t => linkTest t.1.1 t.1.2 t.2)

def factor (m : Mark) := 2^m.shearBits * (schedule m.extra).length

def Agrees (u : Switch.Mark s) (m : Mark) :=
  ∀ c ∈ m.classes, (c.trials.map (fun t => t.cut.points)).sum =
    factor m * Motion.amount u 3 (Orb.mat 3 (decode c.rep))

theorem common (u : Switch.Mark s) {m : Mark} (hg : Agrees u m)
    (hv : ValidRows (Motion.group u) (m.classes.map line)) :
    m.points = factor m * u.points 3 := by
  rw [Motion.weighted u 3 hv,List.map_map,Mark.points]
  have mul (xs : List ℕ) (k : ℕ) : k * xs.sum = (xs.map (k * ·)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.sum_cons,Nat.mul_add,ih,List.map_cons]
  rw [mul,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  change c.weight * (c.trials.map (fun t => t.cut.points)).sum =
    factor m * (c.weight * Motion.amount u 3 (Orb.mat 3 (decode c.rep)))
  rw [hg c hc,Nat.mul_left_comm]

theorem divide (u : Switch.Mark s) {x : Row} {m : Mark} {p : Orb.Pack 3}
    (ht : linkTest x p m = true) (hv : ValidRows (Motion.group u) p.lines)
    (hg : Agrees u m) :
    u.points 3 / x.order = m.points / m.divisor := by
  simp only [linkTest,Bool.and_eq_true,beq_iff_eq] at ht
  have hh : 0 < (schedule m.extra).length := by
    unfold schedule
    cases m.extra with
    | zero => decide +kernel
    | succ k =>
      cases k <;> simp
  have hf : 0 < factor m := Nat.mul_pos (by positivity) hh
  have he : m.divisor = factor m * x.order := by
    rw [ht.1.2,Mark.divisor,factor]
    ac_rfl
  rw [common u hg (ht.2.symm ▸ hv),he,Nat.mul_div_mul_left _ _ hf]

structure Linked (gs : List Root.PQ) (xs : List Row) (ps : List (Orb.Pack 3))
    (ms : List Mark) : Prop where
  packs : xs.length = ps.length
  rows : xs.length = ms.length
  classes : ∀ i, fits gs (xs.get i) (ps.get (i.cast packs)) = true
  check : ∀ i, linkTest (xs.get i) (ps.get (i.cast packs)) (ms.get (i.cast rows)) = true

theorem linked (hp : matched gs xs ps = true) (ht : linkAll xs ps ms = true) :
    Linked gs xs ps ms := by
  obtain ⟨hl,hc⟩ := matching hp
  obtain ⟨hr,ha⟩ := Bool.and_eq_true_iff.mp ht
  have he := eq_of_beq hr
  refine ⟨hl,he,hc,?_⟩
  intro i
  have hi : i.val < ((xs.zip ps).zip ms).length := by simp [← hl,← he]
  simpa [List.getElem_zip] using List.all_eq_true.mp ha _ (List.getElem_mem hi)

namespace Index

variable (b : Index A ws gs xs)

def Required (hl : Linked gs xs ps ms) :=
  ∀ i, Agrees (b.mark i) (ms.get (i.cast hl.rows))

theorem finish (ha : Exhausts gs A.s) (hl : Linked gs xs ps ms) (h : b.Required hl) :
    (∑ i, (b.mark i).points 3 / (xs.get i).order) = total ms := by
  unfold total
  rw [list_sum_fin]
  refine Fintype.sum_equiv (finCongr hl.rows) _ _ fun i => ?_
  exact divide _ (hl.check i) (b.classes ha i (hl.classes i)) (h i)

end Index

#print axioms common
#print axioms divide
#print axioms linked
#print axioms Index.finish

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
