module

public import Gruppen2048.LayerRootScan

/-! Lift precisely those parent matrices that fix the lower image. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Wide Third.Support Orb

variable {d e h k n : ℕ} {M N : List PQ} {l : Rays} {A : Datum d e h} {w : Wire}

structure Lift (A : Datum d e h) (y : PQ) : Prop where
  p : Encodes (pick d y.1) y.1
  z : Encodes (pick h y.2) y.2
  admits : ∃ Q, A.Admits A (pick d y.1,Q,pick h y.2)

structure Active (A : Datum d e h) (N : List PQ) : Prop where
  valid : ∀ y ∈ N, Lift A y
  all : ∀ P Q Z, A.Admits A (P,Q,Z) → ∃ y ∈ N, Equivalent A.s P (pick d y.1) ∧ Encodes Z y.2 ∧
    A.Admits A (pick d y.1,Q,Z)

def accepts (d e h : ℕ) (w : Wire) (x y : PQ) :=
  decide (x.1 = y.1) && decide (GoodMatrix h y.2) &&
    (List.range e).all fun j =>
      Nat.beq (applyBits y.2 w.sq[j]!) (applyBits w.sq x.2[j]!) &&
      (List.range d).all fun i =>
        Nat.beq (applyBits y.2 (w.act[i]!)[j]!) (bil2 w.act x.1[i]! x.2[j]!)

def certifies (d e h : ℕ) (w : Wire) (l : Rays) (M N : List PQ) :=
  let v := w.tag h (units d) (units e) l
  (N.all fun y => M.any fun x => accepts d e h w x y) &&
    (M.all fun x => !(Nat.beq (w.tag h x.1 x.2 l) v) || N.any fun y => decide (x.1 = y.1))

theorem lift_ok {x y : PQ} (hf : w.Fits A.S A.B) (hx : Change A.s x)
    (ht : accepts d e h w x y = true) : Lift A y := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Nat.beq_eq] at ht
  obtain ⟨⟨he,hz⟩,ht⟩ := ht
  obtain ⟨Z,hZ⟩ := exists_basis hz
  have hm : (low A).Maps (low A) (pick d x.1).toLinearMap (pick e x.2).toLinearMap
      Z.toLinearMap := by
    apply (Ops.maps_iff ..).mpr
    constructor
    · intro j
      have hh := congrArg (unpack h) (ht j.val j.isLt).1
      rw [hZ.apply,← hf.sq.eq j,hf.sq.apply,← hx.q.2.2 j] at hh
      exact fun i => congrFun hh i
    · intro i j
      have hh := congrArg (unpack h) ((ht j.val j.isLt).2 i.val i.isLt)
      rw [hZ.apply,← hf.act.eq i j,hf.act.apply,← hx.p.2.2 i,← hx.q.2.2 j] at hh
      exact fun k => congrFun hh k
  constructor
  · rw [← he]; exact hx.p
  · rwa [pick_eq hZ]
  · rw [← he,pick_eq hZ]
    exact ⟨_,hx.quad_eq,hm.1,hm.2⟩

theorem active (act : Action A.s M) (hf : w.Fits A.S A.B)
    (hc : certifies d e h w l M N = true) : Active A N := by
  simp only [certifies,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',Nat.beq_eq,decide_eq_true_eq] at hc
  have hv (y) (hy : y ∈ N) : Lift A y := by
    obtain ⟨x,hx,ht⟩ := hc.1 y hy
    exact lift_ok hf (act.valid x hx) ht
  refine ⟨hv,?_⟩
  intro P Q Z hg
  obtain ⟨x,hx,hQ,hm,he⟩ := act.matches rfl rfl hg
  have hP := (act.valid x hx).p
  have eq : w.tag h x.1 x.2 l = w.tag h (units d) (units e) l :=
    ((tag_eq (a := low A) hf hP hQ l).symm.trans (low_mark hm l).symm).trans
      (tag_eq (a := low A) hf (units_ok d) (units_ok e) l)
  have he := hc.2 x hx
  simp only [eq,Nat.beq_refl,Bool.true_eq_false,false_or] at he
  obtain ⟨y,hy,hxy⟩ := he
  rw [hxy] at he hm
  obtain ⟨Q',hg'⟩ := (hv y hy).admits
  obtain rfl : Q' = Q := middle_match_unique _ _ _ _ _ hg'.quad_eq hm.quad_eq
  have hz : pick h y.2 = Z := LinearEquiv.toLinearMap_injective (solve_values_ext A.full
    (fun z => (hg'.square_eq z).trans (hm.square_eq z).symm)
    (fun x z => (hg'.action_eq x z).trans (hm.action_eq x z).symm))
  exact ⟨y,hy,he,hz ▸ (hv y hy).z,hm⟩

theorem upper_scan {rows : List Wire} (b : Fin rows.length → Next A k)
    (hf : ∀ i, (rows.get i).Fits (b i).T (b i).C)
    (act : Active A N) (hs : Scan k (grass n k) N l rows = true)
    (hd : Module.finrank F (allowed A) ≤ n) :
    Assembly (Orb.family b) (fun _ : Fin 1 => A) := by
  apply single
  · choose i x hx hm using images k rows N l
    choose Q hQ using fun j => (act.valid _ (hx j)).admits
    let B j := pull (hQ j) (b (i j))
    have he (j) : mark (high ⟨A,B j⟩) 1 1 l = (rows.flatMap (tags k N l)).get j :=
      (high_mark (hQ j) (pull_link (hQ j) (b (i j))) l).trans
        ((tag_eq (a := high ⟨A,b (i j)⟩) (hf _) (act.valid _ (hx j)).p
          (act.valid _ (hx j)).z l).trans (hm j))
    apply Orb.Above.enumerate B hd (by rw [Nat.card_fin]; exact (scanned hs).1)
    · intro j t hj
      apply (scanned hs).2.get_inj_iff.mp
      rw [← he,← he]
      exact high_mark (P := 1) (Q := 1) (Z := 1) (Datum.Admits.refl _) hj l
    · exact fun j => ⟨i j,_,pull_link (hQ j) (b (i j))⟩
  · intro i j P hp
    have hp0 := hp
    obtain ⟨Q,Z,_,hg,_,_⟩ := hp0
    obtain ⟨x,hx,hp',hq,hm⟩ := act.all P Q Z hg
    obtain ⟨y,hy,hi,hj,hn⟩ := act.all 1 1 1 (Datum.Admits.refl _)
    apply tag_apart hs i j (mem_tags.mpr ⟨y,hy,rfl⟩)
    have h1 := high_mark (b := b i) (c := b j) hm (hp'.link rfl hp) l
    have h2 := high_mark (b := b i) (c := b i) hn (hi.link rfl (Link.refl _)) l
    exact mem_tags.mpr ⟨x,hx,((tag_eq (a := high ⟨A,b j⟩) (hf j) (act.valid _ hx).p hq l).symm.trans
      h1.symm).trans (h2.trans (tag_eq (a := high ⟨A,b i⟩) (hf i) (act.valid _ hy).p hj l))⟩

#print axioms upper_scan
#print axioms active

end Gruppen2048.Binary.Fourth.Layer.Root
