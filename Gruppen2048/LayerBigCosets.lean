module

public import Gruppen2048.LayerBigTrace

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

variable {d e h k : ℕ} {A : Datum d e h} {w : Wire} {l : Rays} {M N : List PQ}

abbrev FixLower (A : Datum d e h) :=
  {P : First d // ∃ Q Z, A.Admits A (P,Q,Z)}

theorem same_mark {x y : PQ} (hx : Change A.s x) (hy : Change A.s y) (hw : w.Fits A.S A.B)
    {Q : First e} {Z : First h} (he : A.Admits A (pick d x.1 * (pick d y.1)⁻¹,Q,Z)) :
    w.tag h x.1 x.2 l = w.tag h y.1 y.2 l := by
  obtain ⟨V,Y,hV⟩ := lift_parent A.s A _ _ hy.quad_eq
  have hh : (datum V).Admits A
      (pick d x.1 * (pick d y.1)⁻¹ * pick d y.1,Q * pick e y.2,Z * Y) := hV.trans he
  rw [inv_mul_cancel_right] at hh
  have eq : Q * pick e y.2 = pick e x.2 := middle_match_unique _ _ _ _ _ hh.quad_eq hx.quad_eq
  rw [eq] at hh
  rw [← tag_eq (a := low A) hw hx.p hx.q,← tag_eq (a := low A) hw hy.p hy.q,
    ← low_mark hh,← low_mark hV]

theorem lower_card_bound (hw : w.Fits A.S A.B) (hm : ∀ x ∈ M, Change A.s x)
    (hn : (M.map fun x => w.tag h x.1 x.2 l).Nodup) :
    Nat.card (FixLower A) * M.length ≤ Nat.card (Third.Wide.parent A.s) := by
  let := finite_basis d
  let f (z : FixLower A × Fin M.length) : Third.Wide.parent A.s :=
    ⟨z.1.val * pick d (M.get z.2).1,by
      obtain ⟨Q,Z,hQ⟩ := z.1.property
      exact Subgroup.mul_mem _ ((middle_match_iff _ _ _).mpr ⟨Q,hQ.quad_eq⟩)
        ((middle_match_iff _ _ _).mpr ⟨_,(hm _ (M.get_mem z.2)).quad_eq⟩)⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨P,Q,Z,hp⟩,i⟩ ⟨⟨R,S,T,hr⟩,j⟩ h
    have hh : P * pick d (M.get i).1 = R * pick d (M.get j).1 := congrArg Subtype.val h
    have hg : A.Admits A (P⁻¹ * R,Q⁻¹ * S,Z⁻¹ * T) := hr.trans hp.symm
    have hid : P⁻¹ * R = pick d (M.get i).1 * (pick d (M.get j).1)⁻¹ := by
      rw [← mul_inv_eq_iff_eq_mul,mul_assoc] at hh
      rw [← hh,inv_mul_cancel_left]
    rw [hid] at hg
    have htag := same_mark (l := l) (hm _ (M.get_mem i)) (hm _ (M.get_mem j)) hw hg
    have hi : i = j := by
      apply Fin.ext
      exact hn.getElem_inj_iff (hi := by rw [List.length_map]; exact i.isLt)
        (hj := by rw [List.length_map]; exact j.isLt) |>.mp (by
          simp only [List.getElem_map]; exact htag)
    subst j
    have : P = R := mul_right_cancel hh
    subst R
    rfl
  simpa only [Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective f hf

structure Covers (A : Datum d e h) (N : List PQ) : Prop where
  valid : ∀ y ∈ N, Lift A y
  all : ∀ P Q Z, A.Admits A (P,Q,Z) → ∃ y ∈ N, P = pick d y.1 ∧ Encodes Z y.2

theorem covers (hy : ∀ y ∈ N, Lift A y) (hn : (N.map Prod.fst).Nodup)
    (hb : Nat.card (FixLower A) ≤ N.length) : Covers A N := by
  let := finite_basis d
  let f (i : Fin N.length) : FixLower A :=
    ⟨pick d (N.get i).1,by
      obtain ⟨Q,hQ⟩ := (hy _ (N.get_mem i)).admits
      exact ⟨Q,_,hQ⟩⟩
  have hf : Function.Injective f := by
    intro i j he
    have hh : pick d (N.get i).1 = pick d (N.get j).1 := congrArg Subtype.val he
    have hi := (hy _ (N.get_mem i)).p
    rw [hh] at hi
    have heq := enc_unique hi (hy _ (N.get_mem j)).p
    apply Fin.ext
    apply (hn.getElem_inj_iff (hi := by rw [List.length_map]; exact i.isLt)
      (hj := by rw [List.length_map]; exact j.isLt)).mp
    rw [List.getElem_map,List.getElem_map]
    exact heq
  refine ⟨hy,fun P Q Z hg => ?_⟩
  obtain ⟨i,hi⟩ := saturate f hf (by rwa [Nat.card_fin]) ⟨P,Q,Z,hg⟩
  have hh : pick d (N.get i).1 = P := congrArg Subtype.val hi
  subst P
  obtain ⟨Q',hg'⟩ := (hy _ (N.get_mem i)).admits
  obtain rfl : Q' = Q := middle_match_unique _ _ _ _ _ hg'.quad_eq hg.quad_eq
  have hz : pick h (N.get i).2 = Z := LinearEquiv.toLinearMap_injective (solve_values_ext A.full
    (fun z => (hg'.square_eq z).trans (hg.square_eq z).symm)
    (fun x z => (hg'.action_eq x z).trans (hg.action_eq x z).symm))
  exact ⟨_,N.get_mem i,rfl,hz ▸ (hy _ (N.get_mem i)).z⟩

theorem Covers.active (hc : Covers A N) : Active A N := by
  refine ⟨hc.valid,fun P Q Z hg => ?_⟩
  obtain ⟨y,hy,rfl,hz⟩ := hc.all _ _ _ hg
  exact ⟨y,hy,⟨fun _ h => h,fun _ h => h⟩,hz,hg⟩

#print axioms lower_card_bound
#print axioms covers


end Gruppen2048.Binary.Fourth.Layer.Big
