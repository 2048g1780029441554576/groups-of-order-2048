module

public import Gruppen2048.CubicSmallCount
public import Gruppen2048.CubicSmallCross

/-! A complete orbit certificate uses a scalar key for most pairs and
a cross comparison only within a bucket of equal keys. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Cover

open Pairing Wide Moment Witness

variable {d n e h k : ℕ} {ps : Places} {s t : Family d e}

def key (r : Row) := r.dim * 2^128 + r.sig

def apart (d : ℕ) (ps : Places) (a b : Row) : Bool :=
  !(Nat.beq (key a) (key b)) || Cross.different d (Cross.paint d ps a.rs)
    (Cross.paint d ps b.rs) (a.steps.map Prod.fst)

theorem apart_sound (hp : GoodPlaces d n ps) (hd : d ≤ 6) {a b : Row}
    (hs : SolveRows hp s a.rs) (ht : SolveRows hp t b.rs)
    (js : Module.finrank F (solveSpace s) = a.dim) (jt : Module.finrank F (solveSpace t) = b.dim)
    (cs : cubes s = a.sig) (ct : cubes t = b.sig)
    (ha : apart d ps a b = true) (P : First d) :
    movedSpace P (middleSpace s) ≠ middleSpace t := by
  intro he
  have hx : a.dim = b.dim := by
    rw [← js,← jt,← dimT_middle,← dimT_middle,← he,dimT_moved]
  have hy : a.sig = b.sig := cs.symm.trans ((cubes_eq P he).trans ct)
  have hk : key a = key b := by rw [key,key,hx,hy]
  have hu : Cross.different d (Cross.paint d ps a.rs) (Cross.paint d ps b.rs)
      (a.steps.map Prod.fst) = true := by
    simpa [apart,hk,Nat.beq_eq] using ha
  exact Cross.different_sound (Cross.paint_matches hp hd hs)
    (Cross.paint_matches hp hd ht) hu P he

theorem same_total (he : middleSpace s = middleSpace t) (h : ℕ) :
    parentTotal s h = parentTotal t h := by
  classical
  let := Fintype.ofFinite (Datum.BaseTypes d e h)
  rw [parentTotal_eq,parentTotal_eq]
  unfold ParentMaps
  rw [he]

def mass (d : ℕ) (r : Row) := framesCalc d d / r.stab

theorem profile (hp : GoodPlaces d n ps) (he : e ≤ n) (hd : d ≤ 6)
    (hs : d+e+h = 11) (hd' : 0 < d) (he' : 0 < e) (hh : 0 < h)
    (L : List Row) (hL : L.all (checkRow d n e (tables d ps)) = true)
    (hsep : L.Pairwise fun a b => apart d ps a b = true)
    (hm : frames n e / frames e e ≤ (L.map (mass d)).sum)
    (hv : Result hp e h (L.map Row.rs) k) : profileCount [d,e,h] = k := by
  have hrow (i : Fin L.length) := checkRow_sound hp hd (List.all_eq_true.mp hL _ (L.get_mem i))
  choose f hf hstab hdim hsig hpos using hrow
  have hn (i j : Fin L.length) (hij : i < j) :=
    apart_sound hp hd (hf i) (hf j) (hdim i) (hdim j) (hsig i) (hsig j)
      (List.pairwise_iff_get.mp hsep i j hij)
  have hu (i j : Fin L.length) (P : First d)
      (hx : movedSpace P (middleSpace (f i)) = middleSpace (f j)) : i = j := by
    rcases lt_trichotomy i j with hl|he|hl
    · exact (hn i j hl P hx).elim
    · exact he
    · apply (hn j i hl P⁻¹ _).elim
      rw [← hx,← movedSpace_mul,inv_mul_cancel,movedSpace_one]
  have hc (i : Fin L.length) : mass d (L.get i) * Nat.card (parent (f i)) ≤ frames d d := by
    rw [mass,← framesCalc_eq]
    exact (Nat.mul_le_mul_left _ (hstab i)).trans (Nat.div_mul_le_self _ _)
  have eq (g : Row → ℕ) : (L.map g).sum = ∑ i, g (L.get i) := by
    rw [← Fin.sum_univ_getElem]
    exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => by simp
  rw [eq] at hm
  rw [count_exact hp he hs hd' he' hh f (fun i => mass d (L.get i)) hu hc hm,
    ← hv.2,List.map_map,eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hg := hv.1 _ (List.mem_map.mpr ⟨_,L.get_mem i,rfl⟩)
  rw [Function.comp_apply,contribution,dite_eq_left hg]
  exact same_total ((rows_middle hp (hf i)).trans (rows_middle hp (family_rows hp hg)).symm) h

#print axioms profile

end Gruppen2048.Binary.Third.Small.Cover
