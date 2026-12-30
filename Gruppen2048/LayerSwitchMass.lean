module

public import Gruppen2048.LayerSwitchTransport
public import Gruppen2048.LayerTallCost

/-! Feste Marke. Die Summe über ihren Stabilisator und alle zulässigen
Ebenen ist die ungemittelte Masse aller zugehörigen Rahmen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Switch
open Third Third.Wide
open scoped Classical
variable {d e h : ℕ} {s : Family d e}

theorem same_fee {a b : Frame d e h 1} (he : key a = key b) : Tall.fee a = Tall.fee b := by
  rw [Tall.fee,Tall.fee,← orbit_card,← orbit_card,← fibre_card,← fibre_card,he]

theorem link_card {a b : Frame d e h 1} (he : key a = key b) :
    Nat.card {P : First d // Link a b P} = Nat.card (stab a) := by
  obtain ⟨P,hP⟩ := key_eq.mp he
  let f (z : stab a) : {R : First d // Link a b R} :=
    ⟨P*z.val, Link.trans z.property hP⟩
  apply Eq.symm
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨fun x y he => Subtype.ext (mul_left_cancel
    (show P*x.val = P*y.val from congrArg Subtype.val he)),?_⟩
  rintro ⟨R,hR⟩
  exact ⟨⟨P⁻¹*R,hR.trans hP.symm⟩,Subtype.ext (mul_inv_cancel_left P R)⟩

namespace Mark
variable (m : Mark s)

instance finite_H : Finite (H m) := by
  let := finite_basis d
  infer_instance

instance nonempty_H : Nonempty (H m) := ⟨⟨1,1,fun _ => rfl,rfl⟩⟩

theorem inner [Fintype (H m)] (U : Rooms m h) :
    (∑ P : H m, Tall.counts (frame m U) P.val) = mass (frame m U) := by
  let r := frame m U
  let j : stab r ↪ H m :=
    ⟨fun z => ⟨z.val, of_link (m := m) (n := m) (U := U) (V' := U) z.property⟩,
      fun _ _ he => Subtype.ext (congrArg (fun z : H m => z.val) he)⟩
  let := Fintype.ofFinite (stab r)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map j)) ?_,Finset.sum_map]
  · unfold mass
    refine Finset.sum_congr rfl fun z _ => ?_
    change Tall.counts r z.val = _
    rw [Tall.counts,dite_eq_left z.property]
  · intro P _ hn
    apply dite_eq_right
    intro hp
    exact hn (Finset.mem_map.mpr ⟨⟨_,hp⟩,Finset.mem_univ _,Subtype.ext rfl⟩)

variable {I : Type} (q : Rooms m h → I)
  (hq : ∀ U V', q U = q V' ↔ key (frame m U) = key (frame m V'))

include hq in
theorem multiplicity [Fintype (Rooms m h)] (U : Rooms m h) :
    Nat.card (H m) = ∑ V' : {V' // q V' = q U}, Nat.card (stab (frame m V'.val)) := by
  let T := {V' // q V' = q U}
  let f (V' : T) := {P : First d // Link (frame m V'.val) (frame m U) P}
  let j : (Σ V' : T, f V') → H m := fun a => ⟨a.2.val,of_link a.2.property⟩
  have hb : Function.Bijective j := by
    constructor
    · rintro ⟨V',P⟩ ⟨W,R⟩ he
      have hp : P.val = R.val := congrArg Subtype.val he
      have hh := (pullback (of_link P.property) U).unique P.property
        (show Link (frame m W.val) (frame m U) P.val by rw [hp]; exact R.property)
      have : V' = W := Subtype.ext hh
      subst W
      exact congrArg (Sigma.mk V') (Subtype.ext hp)
    · intro P
      obtain ⟨V',hl,_⟩ := pullback P.property U
      exact ⟨⟨⟨V',(hq _ _).mpr (key_eq.mpr ⟨_,hl⟩)⟩,⟨P.val,hl⟩⟩,Subtype.ext rfl⟩
  let := finite_basis d
  rw [← Nat.card_congr (Equiv.ofBijective j hb),Nat.card_sigma]
  exact Finset.sum_congr rfl fun V' _ => link_card ((hq _ _).mp V'.property)

include hq in
theorem balance [Fintype (H m)] [Fintype (Rooms m h)] [Fintype I]
    (hs : Function.Surjective q) (fee : I → ℕ) (hf : ∀ U, Tall.fee (frame m U) = fee (q U)) :
    (∑ P : H m, ∑ U : Rooms m h, Tall.counts (frame m U) P.val) = Nat.card (H m) * ∑ i, fee i := by
  rw [Finset.sum_comm,Finset.mul_sum,← Fintype.sum_fiberwise q]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨U,rfl⟩ := hs i
  rw [multiplicity m q hq U,Finset.sum_mul]
  refine Finset.sum_congr rfl fun V' _ => ?_
  have he := (hf V'.val).trans (congrArg fee V'.property)
  rw [inner,burnside,← he, Tall.fee,← orbit_card,mul_comm]

#print axioms inner
#print axioms multiplicity
#print axioms balance
end Mark
end Gruppen2048.Binary.Fourth.Layer.Switch
