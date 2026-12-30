module

public import Gruppen2048.LayerRootRowSwitchCharge
public import Gruppen2048.LayerRootRowSwitchInvariant
public import Gruppen2048.LayerOrbSmall

/-! A reused pattern contains exactly the matrices that fix the row. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Pairing Third.Wide Third.Support Orb Switch Eval

variable {h : ℕ} {A : Datum 3 4 h} {ws : List ℕ} {gs : List Root.PQ}
  {xs : List Row}

def fixed (gs : List Root.PQ) (x : Row) : List Mat :=
  ((List.finRange gs.length).filter fun j => x.images[j.val]? == some x.ix).map
    (fun j => (gs.get j).1)

theorem mem_fixed (x : Row) (g : Mat) (he : gs.length = x.images.length) :
    g ∈ fixed gs x ↔ ∃ j : Fin gs.length, x.ix = x.images.get (j.cast he) ∧ (gs.get j).1 = g := by
  simp only [fixed,List.mem_map,List.mem_filter,List.mem_finRange,true_and,beq_iff_eq]
  have hh (j : Fin gs.length) :
      x.images[j.val]? = some x.ix ↔ x.ix = x.images.get (j.cast he) := by
    rw [List.getElem?_eq_getElem (j.isLt.trans_eq he),Option.some.injEq]
    exact eq_comm
  simp only [hh]

def fits (gs : List Root.PQ) (x : Row) (p : Orb.Pack 3) : Bool :=
  let ys := fixed gs x
  (p.cols.all ys.contains) && (ys.all p.cols.contains)

theorem fits_iff {p : Orb.Pack 3} {x : Row} (hf : fits gs x p = true) (t : Mat) :
    t ∈ p.cols ↔ t ∈ fixed gs x := by
  simp only [fits,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hf
  exact ⟨hf.1 t,hf.2 t⟩

namespace Index

variable (b : Index A ws gs xs)

theorem exact (ha : Exhausts gs A.s) (i : Fin xs.length) :
    Orb.Exact (Motion.group (b.mark i)) (fixed gs (xs.get i)) := by
  intro P
  change Switch.Mark.carries (b.mark i) (b.mark i) P ↔ _
  have v := b.ok _ (xs.get_mem i)
  constructor
  · intro hp
    have hm : P ∈ Third.Wide.parent A.s := by
      obtain ⟨Q,hq,_⟩ := hp
      exact (middle_match_iff _ _ _).mpr ⟨Q,hq⟩
    obtain ⟨j,rfl⟩ := ha.all P hm
    exact ⟨_,(mem_fixed _ _ v.len).mpr ⟨j,(b.on_row i i j).mp hp,rfl⟩,
      (b.lift _ (gs.get_mem j)).p⟩
  · rintro ⟨t,ht,he⟩
    obtain ⟨j,hj,rfl⟩ := (mem_fixed _ _ v.len).mp ht
    rw [← pick_eq he]
    exact (b.on_row i i j).mpr hj

theorem classes (ha : Exhausts gs A.s) (i : Fin xs.length)
    {p : Orb.Pack 3} (hf : fits gs (xs.get i) p = true) :
    ValidRows (Motion.group (b.mark i)) p.lines := by
  apply p.valid
  intro P
  rw [b.exact ha i P]
  simp only [fits_iff hf]

theorem points (ha : Exhausts gs A.s) (i : Fin xs.length)
    {p : Orb.Pack 3} (hf : fits gs (xs.get i) p = true) :
    (b.mark i).points 3 = (p.lines.map (Orb.value (Motion.amount (b.mark i) 3))).sum :=
  Motion.weighted _ _ (b.classes ha i hf)

end Index

def matched (gs : List Root.PQ) (xs : List Row) (ps : List (Orb.Pack 3)) :=
  (xs.length == ps.length) && (xs.zip ps).all (fun t => fits gs t.1 t.2)

theorem matching {ps : List (Orb.Pack 3)} (ht : matched gs xs ps = true) :
    ∃ he : xs.length = ps.length, ∀ i, fits gs (xs.get i) (ps.get (i.cast he)) = true := by
  obtain ⟨h,hf⟩ := Bool.and_eq_true_iff.mp ht
  exact ⟨eq_of_beq h,fun i => List.all_eq_true.mp hf _ (coords (eq_of_beq h) i)⟩

#print axioms Index.exact
#print axioms Index.classes
#print axioms Index.points
#print axioms matching

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
