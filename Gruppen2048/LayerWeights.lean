module

public import Gruppen2048.LayerBatch
public import Gruppen2048.LayerCount

/-! Die Blockgewichte zählen nachweislich alle Stabilisatorelemente
genau einmal, wenn die angegebene Partition und ihre Fasergrößen
nachgewiesen sind. Eine Verfeinerung von Konjugationsklassen genügt. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

theorem list_sum_fin {X : Type} (xs : List X) (f : X → ℕ) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
  rw [← Fin.sum_univ_getElem]
  exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => by simp

theorem conjugate_count {G X : Type} [Group G] [MulAction G X]
    (p q g : G) (hg : p * g = g * q) :
    Nat.card (MulAction.fixedBy X q) = Nat.card (MulAction.fixedBy X p) := by
  let e : MulAction.fixedBy X q ≃ MulAction.fixedBy X p :=
    { toFun := fun x => ⟨g • x.val,by
        change p • g • x.val = g • x.val
        rw [← mul_smul,hg,mul_smul,show q • x.val = x.val from x.property]⟩
      invFun := fun y => ⟨g⁻¹ • y.val,by
        change q • g⁻¹ • y.val = g⁻¹ • y.val
        apply (MulAction.injective g)
        change g • (q • g⁻¹ • y.val) = g • (g⁻¹ • y.val)
        rw [← mul_smul,← hg,mul_smul,smul_inv_smul,show p • y.val = y.val from y.property]⟩
      left_inv := fun _ => Subtype.ext (inv_smul_smul _ _)
      right_inv := fun _ => Subtype.ext (smul_inv_smul _ _) }
  exact Nat.card_congr e

theorem weighted_sum {X I : Type} [Fintype X] [Fintype I] (f : X → I) (w : I → ℕ)
    (hw : ∀ i, Nat.card {x // f x = i} = w i) (a : X → ℕ) (b : I → ℕ)
    (he : ∀ x, a x = b (f x)) :
    ∑ x, a x = ∑ i, w i * b i := by
  classical
  rw [← (Equiv.sigmaFiberEquiv f).sum_comp a,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hw i,Nat.card_eq_fintype_card,← smul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  exact Finset.sum_congr rfl fun x _ => (he x.val).trans (congrArg b x.property)

variable {d e h k : ℕ} (a : Frame d e h k) (u : Eval.Block)

structure Grouping where
  rep : Fin u.entries.length → stab a
  part : stab a → Fin u.entries.length
  weight : ∀ i, Nat.card {g // part g = i} = (u.entries.get i).weight
  conj : ∀ g, ∃ t, g * t = t * rep (part g)

theorem grouped (w : Grouping a u) (hu : u.check = true)
    (he : ∀ i, Nat.card (MulAction.fixedBy (Fibre a) (w.rep i)) =
      Eval.value (u.entries.get i).code) : mass a / Nat.card (stab a) = u.term := by
  classical
  let := Fintype.ofFinite (stab a)
  have ho : Nat.card (stab a) = u.order := by
    rw [card_total_fibers w.part]
    simp only [Eval.Block.check,Bool.and_eq_true,beq_iff_eq] at hu
    rw [← hu.1.1.2,list_sum_fin]
    exact Finset.sum_congr rfl fun i _ => w.weight i
  rw [ho,Eval.Block.term,Eval.Block.num,list_sum_fin]
  congr 1
  apply weighted_sum w.part _ w.weight
  intro g
  obtain ⟨t,ht⟩ := w.conj g
  exact (conjugate_count (X := Fibre a) _ _ _ ht).symm.trans (he _)

#print axioms grouped

end Gruppen2048.Binary.Fourth.Layer
