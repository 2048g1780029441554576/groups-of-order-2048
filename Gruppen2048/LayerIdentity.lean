module

public import Gruppen2048.LayerSwap

/-! Für das neutrale Element gilt der Rangtausch auf jeder Faser
ohne Voraussetzungen über auszuwertende Verschiebungen. Der Aufwand
in der Summe hängt nur von der Dimension des Scherkerns ab. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third

attribute [local instance] lowerGroup restGroup

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r)

theorem section_exists (r : Next A k) :
    ∃ v : LowerQuot r →ₗ[F] Lower r, ∀ q, (LinearMap.range (lowerMap r)).mkQ (v q) = q := by
  let W := LinearMap.range (lowerMap r)
  obtain ⟨v,hv⟩ := W.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr W.mkQ_surjective)
  exact ⟨v,LinearMap.congr_fun hv⟩

noncomputable def lowerSection (r : Next A k) := (section_exists r).choose

noncomputable def topQ (r : Next A k) := (J A.s 1 r.T r.C).mkQ

theorem topQ_ker (r : Next A k) : J A.s 1 r.T r.C ≤ LinearMap.ker (topQ r) := by
  rw [topQ,Submodule.ker_mkQ]

theorem identity_fixed [Fintype (Rest r)] :
    2^Module.finrank F (Rest r) * Nat.card (Points r) =
      2^Module.finrank F ((Pair d → Vec k) ⧸ J A.s 1 r.T r.C) *
        (∑ t : Rest r, solutions (Module.finrank F (LowerQuot r))
          ((topQ r).comp ((slopeMap t).comp (lowerSection r)))
          (-o.restMap 0 (topQ r) (topQ_ker r) t)) := by
  have : Finite (ActionData d e k) := Module.finite_of_finite F
  have : Finite (Vec e →ₗ[F] Vec k) := Module.finite_of_finite F
  have : Finite (Lower r) := by infer_instance
  have : Finite (LowerQuot r) := Finite.of_surjective _
    (LinearMap.range (lowerMap r)).mkQ_surjective
  have : Module.Finite F (LowerQuot r) := Module.Finite.of_finite
  let : Fintype (LowerQuot r) := Fintype.ofFinite _
  have hi : Function.Bijective (fun q => o.indexOf (0 + lowerSection r q)) := by
    simp only [zero_add]
    exact o.lower_bijective _ (section_exists r).choose_spec
  have hs (z : Points r) (_ : (1 : Sym r) • z = z) :
      ∃ s, z ∈ o.cell (0 + lowerSection r s) := by
    obtain ⟨s,hs⟩ := hi.2 (o.projectCell z)
    exact ⟨s,(o.projectCell_eq _ _).mp hs.symm⟩
  have hl (s : LowerQuot r) : (1 : Sym r) • o.classOf (0+lowerSection r s,0) =
      o.classOf (0+lowerSection r s,0) := one_smul _ _
  have hk : LinearMap.ker (topQ r) =
      J A.s 1 r.T r.C ⊔ LinearMap.range (deltaTop (1 : Sym r).val (MulEquiv.refl (V k))) := by
    have hz : deltaTop (1 : Sym r).val (MulEquiv.refl (V k)) = 0 := by
      apply LinearMap.ext
      intro p
      change topLinear 1 (MulEquiv.refl (V k)) p - p = 0
      rw [top_one,sub_self]
    rw [hz,LinearMap.range_zero,sup_bot_eq,topQ,Submodule.ker_mkQ]
  have he : Nat.card (MulAction.fixedBy (Points r) (1 : Sym r)) = Nat.card (Points r) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => one_smul _ _))
  have hh := o.fixed_swap 1 0 (lowerSection r) (topQ r) (topQ_ker r) 0 0
    (OnTop.one _) (fun _ => 0) hi.1 hs hl (Submodule.mkQ_surjective _) hk
    (fun s => by rw [map_zero,LinearMap.zero_apply,zero_add])
  simpa only [he,sub_zero,zero_sub] using hh

#print axioms identity_fixed

end Gruppen2048.Binary.Fourth.Layer.Start
