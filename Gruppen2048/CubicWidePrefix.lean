module

public import Gruppen2048.CubicWideSmall

/-! Stabilizers of a plane of products with a common factor. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Three

open Pairing

variable {d n m : ℕ} {s : Family d 2} {ps : Places} {rs : List ℕ}

def sharedAt (hp : GoodPlaces d m ps) (hr : SolveRows hp s rs)
    (i : Fin d) (j : Fin 2 → Fin d) (p : Fin 2 → Fin m) (hj : Function.Injective j)
    (hrp : ∀ k, rs[k.val]! = 2^(p k).val)
    (hps : ∀ k, ps[(p k).val]! = (i.val,(j k).val)) : Shared s where
  l := coordForm i
  w := LinearMap.pi (fun k => coordForm (j k))
  nonzero := ⟨unit i,ite_eq_left rfl⟩
  onto v := ⟨Function.extend j v 0,funext (hj.extend_apply v 0)⟩
  eq x y := by
    funext k
    have hh := (places_get hp (p k)).symm.trans (hps k)
    rw [cross_unit hp hr k (p k) (hrp k),Fin.ext (Prod.mk.inj hh).1,Fin.ext (Prod.mk.inj hh).2]
    rfl

theorem member (R : Shared s) (P : First d) (Q : First 2)
    (hl : ∀ x, R.l (P x) = R.l x) (hw : ∀ x, R.w (P x) = Q (R.w x)) :
    P ∈ parent s := by
  refine (middle_match_iff _ _ _).mpr ⟨Q,fun x => ?_⟩
  rw [R.quad_eq,R.quad_eq,map_smul,hl,hw]

section Two

variable {t : Family (2+n) 2} (R : Shared t)
    (hl : ∀ x, R.l x = R.w x 0) (hw : ∀ x, R.w x = (coords 2 n x).1)

include hl hw in
theorem moveSmall (i : Fin 2) (P : First (2+n))
    (h : ∀ x, (coords 2 n (P x)).1 = small i (coords 2 n x).1) :
    (∀ x, R.l (P x) = R.l x) ∧ (∀ x, R.w (P x) = small i (R.w x)) := by
  constructor
  · intro x
    rw [hl,hl,hw,hw,h,firstSmall]
  · intro x
    rw [hw,hw,h]

include hl hw in
theorem blockSmall : BlockData t (coords 2 n) small := by
  refine ⟨injSmall,fun P => ⟨fun hp => ?_,?_⟩⟩
  · obtain ⟨Q,hq⟩ := (middle_match_iff t t P).mp hp
    have hQ (v : Vec 2) : Q v 0 = v 0 := by
      obtain ⟨x,rfl⟩ := R.onto v
      rw [R.vector_eq (by decide) P Q hq,← hl,← hl,R.scalar_eq (by decide) P Q hq]
    obtain ⟨i,rfl⟩ := surjSmall Q hQ
    exact ⟨i,fun x => by rw [← hw,← hw,R.vector_eq (by decide) P _ hq]⟩
  · rintro ⟨i,hi⟩
    exact member R P _ (moveSmall R hl hw i P hi).1 (moveSmall R hl hw i P hi).2

end Two

section Three

variable {t : Family (3+n) 2} (R : Shared t)
    (hl : ∀ x, R.l x = (coords 3 n x).1 0) (hw : ∀ x, R.w x = chop (coords 3 n x).1)

include hl hw in
theorem moveUpper (i : Fin 6) (P : First (3+n))
    (h : ∀ x, (coords 3 n (P x)).1 = upper i (coords 3 n x).1) :
    (∀ x, R.l (P x) = R.l x) ∧ (∀ x, R.w (P x) = middle i (R.w x)) := by
  constructor
  · intro x
    rw [hl,hl,h,(splitA _ _).1]
  · intro x
    rw [hw,hw,h,(splitA _ _).2]

theorem chop_ext {v w : Vec 3} (h : v 0 = w 0) (hc : chop v = chop w) : v = w := by
  funext k
  fin_cases k
  · exact h
  · exact congrFun hc 0
  · exact congrFun hc 1

include hl hw in
theorem blockUpper : BlockData t (coords 3 n) upper := by
  refine ⟨injA,fun P => ⟨fun hp => ?_,?_⟩⟩
  · obtain ⟨Q,hq⟩ := (middle_match_iff t t P).mp hp
    obtain ⟨i,rfl⟩ := surjQ Q
    refine ⟨i,fun x => chop_ext ?_ ?_⟩
    · rw [(splitA _ _).1,← hl,← hl,R.scalar_eq (by decide) P _ hq]
    · rw [(splitA _ _).2,← hw,← hw,R.vector_eq (by decide) P _ hq]
  · rintro ⟨i,hi⟩
    exact member R P _ (moveUpper R hl hw i P hi).1 (moveUpper R hl hw i P hi).2

end Three

#print axioms blockSmall
#print axioms blockUpper

end Gruppen2048.Binary.Third.Wide.Three
