module

public import Gruppen2048.CubicWitnessColor

/-! Prüfzeilen für Vertreter: Trennung über eine Zahl, Obergrenze des
Stabilisators über eine Kette, Dimension des Lösungsraums über den Rang.
Zusammen mit den Momenten folgt die Vollständigkeit der Liste. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Witness

open Pairing Wide Moment

variable {d e m : ℕ} {ps : Places}

structure Row where
  rs : List ℕ
  colors : ℕ
  words : List ℕ
  deep : Bool
  steps : List (ℕ × List ℕ)
  stab : ℕ
  dim : ℕ
  sig : ℕ

/-- Feste Tafeln eines Profils. -/
structure Tables where
  a : List ℕ
  b : List ℕ
  c : List ℕ
  v : List ℕ
  s : List (List ℕ)

def tables (d : ℕ) (ps : Places) : Tables :=
  ⟨tableA d ps,tableB d ps,tableC d ps,evalTable d ps,solveTable d ps⟩

def valueOf (ws : List ℕ) (x : ℕ) : ℕ := pack (fun w : ℕ => w.testBit x) ws

def sameList : List ℕ → List ℕ → Bool
  | [], [] => true
  | a::l, b::k => Nat.beq a b && sameList l k
  | _, _ => false

theorem sameList_eq {l k : List ℕ} (h : sameList l k = true) : l = k := by
  induction l generalizing k with
  | nil => cases k with
    | nil => rfl
    | cons => exact absurd h (by simp [sameList])
  | cons a l ih => cases k with
    | nil => exact absurd h (by simp [sameList])
    | cons b k =>
      rw [sameList,Bool.and_eq_true,Nat.beq_eq] at h
      rw [h.1,ih h.2]

def checkRow (d m e : ℕ) (T : Tables) (r : Row) : Bool :=
  Nat.beq r.rs.length e && (r.rs.all fun x => Nat.blt x (2^m)) && Nat.beq (bitRank r.rs) e &&
  Nat.beq (code d T.a T.b T.c r.rs) r.colors && sameList (r.rs.map fun x => applyBits T.v x) r.words &&
  goodChain d r.steps && Nat.blt 0 r.stab &&
  Nat.beq (chain d (shadeOf r.colors) (valueOf r.words) r.deep [0] r.steps) r.stab &&
  Nat.beq (solveDim d T.s r.rs) r.dim &&
  Nat.beq ((List.range (2^d)).map fun x => shadeOf r.colors x^3).sum r.sig

/-- Der Zeilenraum einer Prüfzeile. -/
noncomputable def rowSpan (hp : GoodPlaces d m ps) (r : Row) : Submodule F (Coeffs d) :=
  Submodule.span F (vectors (coeffCodec hp) r.rs)

theorem pack_map {α β : Type} (f : β → Bool) (g : α → β) (l : List α) :
    pack f (l.map g) = pack (fun a => f (g a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,pack,ih,pack]

theorem checkRow_sound (hp : GoodPlaces d m ps) (hd : d ≤ 6) {r : Row}
    (h : checkRow d m e (tables d ps) r = true) :
    ∃ s : Family d e, SolveRows hp s r.rs ∧
      Nat.card {P : First d // movedSpace P (middleSpace s) = middleSpace s} ≤ r.stab ∧
      Module.finrank F (solveSpace s) = r.dim ∧ cubes s = r.sig ∧ 0 < r.stab := by
  simp only [checkRow,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩ := h
  obtain ⟨s,hs⟩ := rows_exists hp (rs := r.rs) (e := e) ⟨h1,h2,h3⟩
  have hcol {x : ℕ} (hx : x < 2^d) : shadeOf r.colors x = shade s (unpack d x) := by
    rw [← h4]
    exact code_shade hp hs hd hx
  have hval {x : ℕ} (hx : x < 2^d) : valueOf r.words x < 2^e ∧
      unpack e (valueOf r.words x) = quad s (unpack d x) := by
    have he : valueOf r.words x = evalWord d ps r.rs x := by
      rw [← sameList_eq h5,valueOf,pack_map]
      rfl
    rw [he]
    exact ⟨(pack_bound _ _).trans_eq (by rw [h1]),evalWord_eq hp hs hx⟩
  refine ⟨s,hs,?_,?_,?_,h7⟩
  · let H : Subgroup (First d) := {
      carrier := {P | movedSpace P (middleSpace s) = middleSpace s}
      one_mem' := movedSpace_one _
      mul_mem' := by
        intro P Q hP hQ
        change movedSpace (P*Q) _ = _
        rw [movedSpace_mul,show movedSpace Q (middleSpace s) = _ from hQ]
        exact hP
      inv_mem' := by
        intro P hP
        change movedSpace P⁻¹ _ = _
        conv_lhs => rw [← show movedSpace P (middleSpace s) = middleSpace s from hP]
        rw [← movedSpace_mul,inv_mul_cancel,movedSpace_one] }
    have hb := chain_bound (fun x hx => hcol hx) (fun x hx => hval hx) H (fun P hP => stab_keeps P hP)
      r.deep r.steps h6 [0] (by
        intro s hs
        rw [List.mem_singleton.mp hs]
        exact Nat.two_pow_pos _) (List.mem_singleton.mpr rfl) (by rw [h8]; exact h7.ne') [] (by
        intro P _ s hs
        rw [List.mem_singleton.mp hs,unpack_zero,map_zero])
    rw [h8] at hb
    refine le_trans (le_of_eq (Nat.card_congr ?_)) hb
    exact Equiv.subtypeEquivRight fun P => ⟨fun h => ⟨h,by simp⟩,fun h => h.1⟩
  · rw [solve_finrank_dim hp hs]
    exact h9
  · rw [cubes,unpack_sum,← h10]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    rw [hcol (List.mem_range.mp hx)]

/-- Beitrag einer Prüfzeile zur Paarmasse. -/
def Row.mass (d : ℕ) (r : Row) : ℕ := framesCalc d d / r.stab * pairWeight r.dim

/-- Vollständigkeit und Eindeutigkeit: jede Familie mit mindestens
zweidimensionalem Lösungsraum gehört zu genau einer Zeile der Liste. -/
theorem rows_cover (hp : GoodPlaces d m ps) (hd : d ≤ 6) (L : List Row)
    (hL : L.all (checkRow d m e (tables d ps)) = true) (ha : ascending (L.map Row.sig) = true)
    (hsum : moment d e 2 + 2*moment d e 0 ≤ (L.map (Row.mass d)).sum + 3*moment d e 1)
    (s : Family d e) (hs : 2 ≤ Module.finrank F (solveSpace s)) :
    ∃! r, r ∈ L ∧ ∃ P : First d, movedSpace P (rowSpan hp r) = middleSpace s := by
  classical
  have hrow (i : Fin L.length) := checkRow_sound hp hd (List.all_eq_true.mp hL _ (List.get_mem L i))
  choose f hf hstab hdim hsig hpos using hrow
  have hspan (i : Fin L.length) : middleSpace (f i) = rowSpan hp (L.get i) := rows_middle hp (hf i)
  have hinj (i j : Fin L.length) (h : (L.get i).sig = (L.get j).sig) : i = j := by
    have hn := ascending_nodup ha
    have hi : i.val < (L.map Row.sig).length := by rw [List.length_map]; exact i.isLt
    have hj : j.val < (L.map Row.sig).length := by rw [List.length_map]; exact j.isLt
    refine Fin.ext ((hn.getElem_inj_iff (hi := hi) (hj := hj)).mp ?_)
    rw [List.getElem_map,List.getElem_map]
    exact h
  have hsep (i j : Fin L.length) (P : First d)
      (h : movedSpace P (middleSpace (f i)) = middleSpace (f j)) : i = j :=
    hinj i j ((hsig i).symm.trans ((cubes_eq P h).trans (hsig j)))
  obtain ⟨i,P,hP⟩ := family_cover f (fun i => framesCalc d d / (L.get i).stab) hsep (fun i => by
      rw [← framesCalc_eq]
      exact (Nat.mul_le_mul_left _ (hstab i)).trans (Nat.div_mul_le_self _ _)) (by
      refine hsum.trans (Nat.add_le_add_right (le_of_eq ?_) _)
      simp only [hdim]
      rw [← Fin.sum_univ_getElem]
      exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => by simp [Row.mass]) s hs
  refine ⟨L.get i,⟨List.get_mem L i,P,by rw [← hspan]; exact hP⟩,?_⟩
  rintro r ⟨hr,Q,hQ⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
  rw [← hspan] at hQ
  refine congrArg L.get (hsep j i (P⁻¹*Q) ?_)
  rw [movedSpace_mul,hQ,← hP,← movedSpace_mul,inv_mul_cancel,movedSpace_one]

end Gruppen2048.Binary.Third.Witness
