module

public import Gruppen2048.LayerRootBatch
public import Gruppen2048.LayerOrbSmall

/-! Die Bilder der beiden Ebenen geben zwei unabhängige Indexschranken.
    Man braucht keine Liste aller Matrizen der Elterngruppe. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Pairing Third.Wide Third.Support Root

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} {w : Wire} {M : List PQ}

theorem mark_left {a : Ops d e h} {P : First d} {Q : First e} {Z : First h}
    (m : a.Maps a P.toLinearMap Q.toLinearMap Z.toLinearMap)
    (p : First d) (q : First e) (l : Rays) : mark a p q l = mark a (P*p) (Q*q) l := by
  let R := ((Small.Tint.dual h).trans Z.symm.dualMap).trans (Small.Tint.dual h).symm
  have hr (z : Vec h) (x : Vec h) : formMap h (R z) (Z x) = formMap h z x := by
    change Small.Tint.dual h ((Small.Tint.dual h).symm (Z.symm.dualMap (Small.Tint.dual h z)))
      (Z x) = Small.Tint.dual h z x
    rw [LinearEquiv.apply_symm_apply]
    change Small.Tint.dual h z (Z.symm (Z x)) = _
    rw [LinearEquiv.symm_apply_apply]
  have he (j) : sample a (P*p) (Q*q) j = Z (sample a p q j) := by
    unfold sample
    split
    · exact (m.2 _ _).symm
    · exact (m.1 _).symm
  unfold mark
  rw [← R.toEquiv.sum_comp (fun z => 2 ^ pack
    (fun j => decide (formMap h z (sample a (P*p) (Q*q) j) = 1)) l)]
  refine Finset.sum_congr rfl fun z _ => ?_
  change _ = 2 ^ pack (fun j => decide (formMap h (R z) (sample a (P*p) (Q*q) j) = 1)) l
  simp only [he,hr]

theorem low_bound (hf : w.Fits A.S A.B) (hv : ∀ x ∈ M, Change A.s x) (l : Rays) :
    Nat.card A.stabilizer * (tags h M l w).length ≤ Nat.card (Third.Wide.parent A.s) := by
  let L := tags h M l w
  choose x hx tx using fun i : Fin L.length => mem_tags.mp (L.get_mem i)
  have hc i := hv _ (hx i)
  let g (i : A.stabilizer × Fin L.length) : Third.Wide.parent A.s :=
    firstMap A i.1 * ⟨pick d (x i.2).1,(middle_match_iff _ _ _).mpr ⟨_,(hc i.2).quad_eq⟩⟩
  have ht (a : A.stabilizer) (i : Fin L.length) :
      L.get i = mark (low A) (g (a,i)).val (a.val.2.1 * pick e (x i).2) l := by
    have ha : A.Admits A a.val := a.property
    rw [← tx i,← tag_eq (a := low A) hf (hc i).p (hc i).q]
    exact mark_left (P := a.val.1) (Q := a.val.2.1) (Z := a.val.2.2)
      ⟨ha.square_eq,ha.action_eq⟩ _ _ _
  have hq (a : A.stabilizer) (i : Fin L.length) (v) :
      (a.val.2.1 * pick e (x i).2) (quad A.s v) = quad A.s ((g (a,i)).val v) := by
    have ha : A.Admits A a.val := a.property
    exact (congrArg a.val.2.1 ((hc i).quad_eq v)).trans (ha.quad_eq _)
  have hi : Function.Injective g := by
    rintro ⟨a,i⟩ ⟨b,j⟩ he
    have hh := hq a i
    rw [he] at hh
    have hu := middle_match_unique _ _ _ _ _ hh (hq b j)
    have hij : L.get i = L.get j := by rw [ht a i,ht b j,he,hu]
    have hn : L.Nodup := List.nodup_eraseDups
    obtain rfl := hn.get_inj_iff.mp hij
    have hab := first_inj A (show firstMap A a = firstMap A b from mul_right_cancel he)
    rw [hab]
  simpa only [Nat.card_prod,Nat.card_fin,L] using Nat.card_le_card_of_injective g hi

theorem high_bound (hf : w.Fits r.T r.C) (hv : ∀ y ∈ M, Lift A y) (l : Rays) :
    Nat.card (stab ⟨A,r⟩) * (tags k M l w).length ≤ Nat.card A.stabilizer := by
  let L := tags k M l w
  let H := stab ⟨A,r⟩
  choose x hx tx using fun i : Fin L.length => mem_tags.mp (L.get_mem i)
  have hc i := hv _ (hx i)
  choose q hq using fun i => (hc i).admits
  choose Q Z U adm ht hb using fun t : H => (show Link ⟨A,r⟩ ⟨A,r⟩ t.val from t.property)
  let g (i : H × Fin L.length) : A.stabilizer :=
    ⟨(i.1.val * pick d (x i.2).1,Q i.1 * q i.2,Z i.1 * pick h (x i.2).2),
      (hq i.2).trans (adm i.1)⟩
  have hm (t : H) (i : Fin L.length) :
      L.get i = mark (high ⟨A,r⟩) (g (t,i)).val.1 (g (t,i)).val.2.2 l := by
    rw [← tx i,← tag_eq (a := high ⟨A,r⟩) hf (hc i).p (hc i).z]
    exact mark_left (P := t.val) (Q := Z t) (Z := lin (U t))
      ⟨fun z => congrArg Multiplicative.toAdd (ht t z),
        fun x z => congrArg Multiplicative.toAdd (hb t x z)⟩ _ _ _
  have hi : Function.Injective g := by
    rintro ⟨a,i⟩ ⟨b,j⟩ he
    have hij : L.get i = L.get j := by rw [hm a i,hm b j,he]
    have hn : L.Nodup := List.nodup_eraseDups
    obtain rfl := hn.get_inj_iff.mp hij
    have hp : a.val * pick d (x i).1 = b.val * pick d (x i).1 :=
      congrArg (fun t : A.stabilizer => t.val.1) he
    have hab : a = b := Subtype.ext (mul_right_cancel hp)
    rw [hab]
  let := Finite.of_injective _ (first_inj A)
  simpa only [Nat.card_prod,Nat.card_fin,L,H] using Nat.card_le_card_of_injective g hi

#print axioms low_bound
#print axioms high_bound
end Gruppen2048.Binary.Fourth.Layer.Orb
