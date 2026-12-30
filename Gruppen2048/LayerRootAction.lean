module

public import Gruppen2048.LayerRootMark

/-! A finite list of parent changes, checked by the parent order bound. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Wide Third.Support Orb

variable {d e h k : ℕ} {s : Family d e} {cs : List (List ℕ)}

abbrev PQ := List ℕ × List ℕ

def good (d e : ℕ) (cs : List (List ℕ)) (x : PQ) :=
  decide (GoodMatrix d x.1) && decide (GoodMatrix e x.2) &&
    (List.range (2^d)).all fun i =>
      let y := applyBits x.1 i
      Nat.beq (applyBits x.2 (bil2 cs i i)) (bil2 cs y y)

structure Change (s : Family d e) (x : PQ) : Prop where
  p : Encodes (pick d x.1) x.1
  q : Encodes (pick e x.2) x.2
  quad_eq : ∀ v, pick e x.2 (quad s v) = quad s (pick d x.1 v)

theorem change_ok (hc : Table2 (crossMap s) cs) {x : PQ} (hg : good d e cs x = true) :
    Change s x := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,Nat.beq_eq] at hg
  obtain ⟨P,hP⟩ := exists_basis hg.1.1
  obtain ⟨Q,hQ⟩ := exists_basis hg.1.2
  constructor
  · rwa [pick_eq hP]
  · rwa [pick_eq hQ]
  · rw [pick_eq hP,pick_eq hQ]
    intro v
    obtain ⟨i,rfl⟩ := (unpack_bijective d).surjective v
    have hh := congrArg (unpack e) (hg.2 i.val i.isLt)
    simp only [hQ.apply,hc.apply,hP.apply,crossMap_apply] at hh
    exact hh

theorem enc_unique {p : First d} {x y : List ℕ} (hx : Encodes p x) (hy : Encodes p y) :
    x = y := by
  apply List.ext_getElem (hx.1.trans hy.1.symm)
  intro i hi hj
  let j : Fin d := ⟨i,hi.trans_eq hx.1⟩
  apply unpack_inj (hx.2.1 _ (List.getElem_mem hi)) (hy.2.1 _ (List.getElem_mem hj))
  rw [← getElem!_pos x i hi,← getElem!_pos y i hj]
  exact (hx.2.2 j).symm.trans (hy.2.2 j)

structure Equivalent (s : Family d e) (P R : First d) : Prop where
  admits : ∀ {h} {A B : Datum d e h} {Q : First e} {Z : First h},
    B.s = s → A.Admits B (P,Q,Z) → A.Admits B (R,Q,Z)
  link : ∀ {h k} {a b : Frame d e h k}, b.1.s = s → Link a b P → Link a b R

structure Action (s : Family d e) (M : List PQ) : Prop where
  valid : ∀ x ∈ M, Change s x
  all : ∀ P ∈ Third.Wide.parent s, ∃ x ∈ M, Equivalent s P (pick d x.1)

theorem action (hc : Table2 (crossMap s) cs) (M : List PQ)
    (hg : M.all (good d e cs) = true) (hu : (M.map Prod.fst).Nodup)
    (hb : Nat.card (Third.Wide.parent s) ≤ M.length) : Action s M := by
  have hm (i : Fin M.length) := change_ok hc (List.all_eq_true.mp hg _ (M.get_mem i))
  let p (i : Fin M.length) : Third.Wide.parent s :=
    ⟨pick d (M.get i).1,(middle_match_iff _ _ _).mpr ⟨_,(hm i).quad_eq⟩⟩
  have hi : Function.Injective p := by
    intro i j he
    have hh : pick d (M.get i).1 = pick d (M.get j).1 := congrArg Subtype.val he
    have hp := (hm i).p
    rw [hh] at hp
    have hx := enc_unique hp (hm j).p
    have he' := List.nodup_iff_injective_get.mp hu
      (a₁ := (⟨i.val,by simpa using i.isLt⟩ : Fin (M.map Prod.fst).length))
      (a₂ := (⟨j.val,by simpa using j.isLt⟩ : Fin (M.map Prod.fst).length))
      (by simpa using hx)
    exact Fin.ext (congrArg (@Fin.val (M.map Prod.fst).length) he')
  refine ⟨fun x hx => change_ok hc (List.all_eq_true.mp hg x hx),?_⟩
  intro P hP
  obtain ⟨i,hi⟩ := saturate p hi (by rwa [Nat.card_fin]) ⟨P,hP⟩
  refine ⟨_,M.get_mem i,?_⟩
  have he : pick d (M.get i).1 = P := congrArg Subtype.val hi
  rw [he]
  exact ⟨fun _ h => h,fun _ h => h⟩

theorem Action.matches {M : List PQ} (act : Action s M)
    {A B : Datum d e h} {P : First d} {Q : First e} {Z : First h}
    (ha : A.s = s) (hb : B.s = s) (hg : A.Admits B (P,Q,Z)) :
    ∃ x ∈ M, Encodes Q x.2 ∧ A.Admits B (pick d x.1,Q,Z) ∧ Equivalent s P (pick d x.1) := by
  have he : ∀ v, Q (quad s v) = quad s (P v) := by
    have hh : ∀ v, Q (quad A.s v) = quad B.s (P v) := hg.quad_eq
    rwa [ha,hb] at hh
  obtain ⟨x,hx,hp⟩ := act.all P ((middle_match_iff _ _ _).mpr ⟨Q,he⟩)
  have hc := act.valid x hx
  have ht := hp.admits hb hg
  have he' : ∀ v, Q (quad s v) = quad s (pick d x.1 v) := by
    have hh : ∀ v, Q (quad A.s v) = quad B.s (pick d x.1 v) := ht.quad_eq
    rwa [ha,hb] at hh
  have hq := middle_match_unique _ _ _ _ _ he' hc.quad_eq
  exact ⟨x,hx,hq.symm ▸ hc.q,ht,hp⟩

#print axioms action
#print axioms Action.matches

end Gruppen2048.Binary.Fourth.Layer.Root
