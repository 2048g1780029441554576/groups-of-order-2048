module

public import Gruppen2048.LayerSwitchRebase

/-! Die gemeinsame Fixpunktgleichung aus Wortwechsel und Verschiebung.
Der Vektor b ist auf unzulässigen Scherungen beliebig. -/
@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third Third.Pairing
attribute [local instance] lowerGroup restGroup
variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r) (P : Sym r)
    {Y : Type} [AddCommGroup Y] [Module F Y] [Module.Finite F Y]
    {U : V k ≃* V k} (ht : OnTop (⟨A,r⟩ : Frame d e h k) P.val U)
    (π : (Pair d → Vec k) →ₗ[F] Y) (hp : Function.Surjective π)
    (hk : LinearMap.ker π = J A.s 1 r.T r.C ⊔ LinearMap.range (deltaTop P.val U))

include ht hp hk in
theorem fixed_word [Fintype (Lower r)]
    (y : Lower r → Lower r) (z : Lower r → Pair d → Vec k)
    (b : Lower r → Params d e h k → Pair d → Vec k)
    (hw : ∀ x, ∃ t, Step (o.raw (x,t)).val
      (o.raw (y x,z x + topLinear P.val U t)).val P.val)
    (hr : ∀ x p, lowerMap r p = y x - x → o.Rebase (y x) x p (b x p - z x)) :
    Nat.card (Params d e h k) * Nat.card (MulAction.fixedBy (Points r) P) =
      2 ^ Module.finrank F Y * Nat.card {v : Lower r × Params d e h k //
        goodPair π v.1 (y v.1) (b v.1) v.2} := by
  have hj : J A.s 1 r.T r.C ≤ LinearMap.ker π := by rw [hk]; exact le_sup_left
  have he (x) : P • o.classOf (x,0) = o.classOf (y x,z x) := by
    obtain ⟨t,hw'⟩ := hw x
    have hh : P • o.classOf (x,t) = o.classOf (y x,z x + topLinear P.val U t) :=
      (smul_iff P _ _).mpr hw'
    simpa only [add_neg_cancel,map_neg,add_assoc,add_zero] using o.affine P ht hh (-t)
  refine o.fixed_joint P ht π hp hk hj y b (fun x => ⟨z x,(he x).symm⟩) ?_ ?_
  · intro x p h
    have eq := o.translate (hr x p h).classes (z x)
    rw [zero_add,sub_add_cancel] at eq
    exact (he x).trans eq
  · intro x p h u
    have hu : lowerMap r u.val = 0 := Subtype.ext u.property
    have h' : lowerMap r (p + u.val) = y x - x := by rw [map_add,hu,add_zero,h]
    have eq := o.restMap_apply x π hj u ((hr x p h).difference h u (hr x _ h'))
    rw [sub_sub_sub_cancel_right,map_sub] at eq
    rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left (deltaWords_add_self _),eq,add_sub_cancel]

#print axioms fixed_word
end Gruppen2048.Binary.Fourth.Layer.Start
