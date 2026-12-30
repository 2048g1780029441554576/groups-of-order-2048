module

public import Gruppen2048.CubicSmallPivot
public import Gruppen2048.CubicWideTargets

/-! A chart certificate needs one check per parameter and column,
independently of the number of assignments. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Packed Wide

variable {h t d e : ℕ} {s : Family d e}

structure Shape (h t : ℕ) where
  q : ℕ
  p : Fin h → Fin t
  code : Fin t → Fin h → ℕ
  sorted : ∀ i j, i < j → p i < p j
  pivot : ∀ i j, code (p i) j = if i = j then 1 else 0
  before : ∀ i a, a < p i → code a i = 0
  bounded : ∀ a i, code a i < q+2
  used : ∀ k : Fin q, ∃ a i, code a i = k.val + 2

namespace Shape

variable (S : Shape h t)

def chart : Chart := (S.q, List.ofFn fun a => List.ofFn (S.code a))

def vector (x : Fin (2^S.q)) (a : Fin t) : Vec h :=
  fun i => if atBit x.val (S.code a i) = 1 then 1 else 0

def echelon (x : Fin (2^S.q)) : Echelon h t where
  col := S.vector x
  pos := S.p
  sorted := fun _ _ h => S.sorted _ _ h
  pivot := by
    intro i
    funext j
    by_cases h : i = j <;> simp [vector, S.pivot, h, atBit, unit]
  before := by
    intro i a ha
    simp [vector, S.before _ _ ha, atBit]

theorem injective : Function.Injective S.echelon := by
  intro x y he
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < S.q
  · obtain ⟨a, i, hi⟩ := S.used ⟨k, hk⟩
    have hv : S.vector x a i = S.vector y a i := congrArg (fun E => E.col a i) he
    change S.code a i = k+2 at hi
    simp only [vector, hi, atBit] at hv
    cases ex : x.val.testBit k <;> cases ey : y.val.testBit k <;> simp_all
  · have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hk)
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hb), Nat.testBit_lt_two_pow (y.isLt.trans_le hb)]

theorem charts_good (L : List (Shape h t)) : Good h (L.map chart) := by
  intro c hc cs hs
  obtain ⟨S, _, rfl⟩ := List.mem_map.mp hc
  change cs ∈ List.ofFn (fun a => List.ofFn (S.code a)) at hs
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hs
  refine ⟨by simp, ?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact S.bounded _ _

def chartList (S : Shape h t) : List (Echelon h t) := List.ofFn S.echelon

theorem chartList_nodup : S.chartList.Nodup :=
  List.nodup_ofFn_ofInjective S.injective

def allRows (L : List (Shape h t)) := L.flatMap chartList

theorem allRows_nodup (L : List (Shape h t)) (hp : (L.map Shape.p).Nodup) :
    (allRows L).Nodup := by
  induction L with
  | nil => simp [allRows]
  | cons S L ih =>
    rw [List.map_cons, List.nodup_cons] at hp
    rw [allRows, List.flatMap_cons, List.nodup_append]
    refine ⟨S.chartList_nodup, ih hp.2, ?_⟩
    intro R hr U ht hu
    subst U
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨T, hT, he⟩ := List.mem_flatMap.mp ht
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp he
    exact hp.1 (List.mem_map.mpr ⟨T, hT, congrArg Echelon.pos hj⟩)

theorem allRows_length (L : List (Shape h t)) :
    (allRows L).length = size (L.map chart) := by
  induction L with
  | nil => rfl
  | cons S L ih =>
    change (S.chartList ++ allRows L).length = _
    rw [List.length_append, chartList, List.length_ofFn, ih, List.map_cons]
    rfl

theorem score_eq (C : Vec t ≃ₗ[F] solveSpace s) (L : List (Shape h t))
    (hp : (L.map Shape.p).Nodup) (hh : h ≤ t)
    (hs : size (L.map chart) = frames t h / frames h h) (P : parent s) :
    parentScore h P =
      ((allRows L).map (fun R => score (ofPair (R.based C)) P.val)).sum := by
  classical
  let := Fintype.ofFinite (Planes s h)
  let planes := (allRows L).map (fun R => R.plane C)
  have hn : planes.Nodup := (allRows_nodup _ hp).map (Echelon.planes_injective C)
  have hd : Module.finrank F (solveSpace s) = t :=
    C.finrank_eq.symm.trans (Interval.finrank_vec_frames t)
  have he : planes.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hn, ← Nat.card_eq_fintype_card,
      planes_card s h (by omega), hd]
    exact (List.length_map _).trans ((allRows_length L).trans hs)
  dsimp only [parentScore]
  rw [← he, List.sum_toFinset _ hn]
  unfold planes
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun R _ =>
    score_pair (R.plane C) (R.based C) rfl P.val)

#print axioms score_eq

end Shape

end Gruppen2048.Binary.Third.Small
