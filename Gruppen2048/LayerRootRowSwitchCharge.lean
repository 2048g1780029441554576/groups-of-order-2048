module

public import Gruppen2048.LayerRootRowSwitchRepresentatives
public import Gruppen2048.LayerRootRowSwitchParents

/-! Exact stabilizers and the decomposition of each parent charge by its marks. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Pairing Third.Wide Third.Support Orb Switch Eval

variable {h : ℕ} {A : Datum 3 4 h} {ws : List ℕ} {gs : List Root.PQ}
  {xs : List Row} {s : Family 3 4}

noncomputable def parentAt (gs : List Root.PQ) (i : Fin gs.length) := pick 3 (gs.get i).1

structure Exhausts (gs : List Root.PQ) (s : Family 3 4) : Prop where
  unique : Function.Injective (parentAt gs)
  all : ∀ P ∈ Third.Wide.parent s, ∃ j : Fin gs.length, pick 3 (gs.get j).1 = P

theorem exhausts (b : Book) (hm : gs.map Prod.fst = b.matrices.map Prod.fst)
    (hs : s = RootBase4.s b.index) : Exhausts gs s := by
  subst s
  have he : gs.length = b.matrices.length := by simpa using congrArg List.length hm
  let f := finCongr he
  have hp (i : Fin gs.length) : parentAt gs i = (b.act (f i)).val := by
    have hc := congrArg (fun ys => (ys : List (List ℕ))[i.val]!) hm
    simp only [getElem!_pos (gs.map Prod.fst) i.val (by simp : i.val < (gs.map Prod.fst).length),
      getElem!_pos (b.matrices.map Prod.fst) i.val (by simp [← he] : i.val < (b.matrices.map Prod.fst).length),
      List.getElem_map] at hc
    exact congrArg (pick 3) hc
  constructor
  · intro i j hh
    apply f.injective
    apply b.full.1
    exact Subtype.ext ((hp i).symm.trans (hh.trans (hp j)))
  · intro P hP
    obtain ⟨i,hi⟩ := b.full.2 ⟨P,hP⟩
    obtain ⟨j,rfl⟩ := f.surjective i
    exact ⟨j,(hp j).trans (congrArg Subtype.val hi)⟩

theorem filter_card {n : ℕ} (a : List ℕ) (k : ℕ) (he : n = a.length) :
    Nat.card {i : Fin n // k = a.get (i.cast he)} = (a.filter (· == k)).length := by
  subst n
  have hh : Nat.card {i : Fin a.length // k = a.get i} =
      ∑ i : Fin a.length, if k = a.get i then (1 : ℕ) else 0 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
  change Nat.card {i : Fin a.length // k = a.get i} = _
  rw [hh]
  clear hh
  induction a with
  | nil => simp
  | cons x a ih =>
    refine (Fin.sum_univ_succ (fun i : Fin (a.length + 1) => if k = (x::a).get i then (1 : ℕ) else 0)).trans ?_
    simp only [List.get_eq_getElem] at ih
    by_cases h : x = k
    · simp [h,ih,Nat.add_comm]
    · simp [h,Ne.symm h,ih]

namespace Index

variable (b : Index A ws gs xs)

theorem order (hg : Exhausts gs A.s) (i : Fin xs.length) :
    Nat.card (Switch.Mark.H (b.mark i)) = (xs.get i).order := by
  let v := b.ok _ (xs.get_mem i)
  let J := {j : Fin gs.length // (xs.get i).ix = (xs.get i).images.get (j.cast v.len)}
  let f : J → Switch.Mark.H (b.mark i) :=
    fun j => ⟨parentAt gs j.val,(b.on_row i i j.val).mpr j.property⟩
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (hg.unique (congrArg Subtype.val he))
  have hs : Function.Surjective f := by
    rintro ⟨P,hP⟩
    have hm : P ∈ Third.Wide.parent A.s := by
      obtain ⟨Q,hq,_⟩ := hP
      exact (middle_match_iff _ _ _).mpr ⟨Q,hq⟩
    obtain ⟨j,rfl⟩ := hg.all P hm
    exact ⟨⟨j,(b.on_row i i j).mp hP⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm.trans
    ((filter_card _ _ v.len).trans v.order)

theorem fees_eq (hg : Exhausts gs A.s) {n : ℕ} {a : Fin n → Frame 3 4 3 1}
    (ha : Root.Block a A.s) :
    fees a = ∑ i, (b.mark i).points 3 / (xs.get i).order := by
  obtain ⟨_,hc⟩ := b.catalog ha hg.all
  change (∑ i, Tall.fee (a i)) = _
  rw [hc.sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Switch.Mark.value,b.order hg i]

theorem charge (u : Book) (hs : A.s = RootBase4.s u.index)
    (hm : gs.map Prod.fst = u.matrices.map Prod.fst) :
    u.charge = ∑ i, (b.mark i).points 3 / (xs.get i).order := by
  have hb : Root.Block u.frames A.s := by rw [hs]; exact u.block
  exact b.fees_eq (exhausts u hm hs) hb

end Index

#print axioms exhausts
#print axioms Index.order
#print axioms Index.charge

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
