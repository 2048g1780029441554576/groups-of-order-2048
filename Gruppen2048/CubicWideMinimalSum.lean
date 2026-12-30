module

public import Gruppen2048.CubicWideMinimalFinish

/-! Sum over the classes whose minimal middle space has the indicated
dimension. Each verified table contributes exactly once in its stratum. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Minimal

open Pairing

variable {d r e h : ℕ}

noncomputable def rankTotal (d e h r : ℕ) :=
  ∑ᶠ i : Types d e h, if Module.finrank F i.out.1.rows = r then 1 else (0 : ℕ)

theorem toRows_dim {s : Family d r} {E : Submodule F (Coeffs d)} (p : ToRows s E) :
    Module.finrank F E = r :=
  (congrArg (fun V : Submodule F (Coeffs d) => Module.finrank F V) p.property.symm).trans
    ((movedSpace_dim _ _).trans (middle_finrank _))

theorem rankTotal_eq {I : Type} [Fintype I] (s : I → Family d r)
    (hc : ∀ a : Root d r h, ∃! i, Nonempty (ToRows (s i) a.val.E)) :
    rankTotal d e h r = ∑ i, supportTotal (s i) e h := by
  classical
  let : Fintype (Types d e h) := Fintype.ofFinite _
  rw [rankTotal,finsum_eq_sum_of_fintype]
  simp only [supportTotal_eq]
  rw [Finset.sum_comm (f := fun i j =>
    if Nonempty (ToRows (s i) (j : Types d e h).out.1.rows) then 1 else (0 : ℕ))]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hr : Module.finrank F j.out.1.rows = r
  · have hx : ∃! i, Nonempty (ToRows (s i) j.out.1.rows) := hc (rootOf ⟨j.out.1,hr⟩)
    obtain ⟨i,hi,hu⟩ := hx
    rw [ite_eq_left hr,Finset.sum_eq_single i,ite_eq_left hi]
    · intro k _ hne
      exact ite_eq_right (fun hk => hne (hu k hk))
    · simp
  · rw [ite_eq_right hr]
    exact (Finset.sum_eq_zero fun _ _ => ite_eq_right fun hh => hr (toRows_dim hh.some)).symm

theorem rank_result {W : List Entry} {L : List Result} (hw : Verified places_good5 r W)
    (hl : (W.map key).Perm (L.map Prod.fst)) (hv : ∀ u ∈ L, Counted r u) :
    rankTotal 5 4 2 r = (L.map Prod.snd).sum := by
  obtain ⟨s,hc,he⟩ := finish hw hl hv
  exact (rankTotal_eq s hc).trans he

theorem profile542_sum : profileCount [5,4,2] =
    rankTotal 5 4 2 2 + rankTotal 5 4 2 3 + rankTotal 5 4 2 4 := by
  classical
  let : Fintype (Types 5 4 2) := Fintype.ofFinite _
  have hcard : Nat.card (Types 5 4 2) = ∑ _j : Types 5 4 2, (1 : ℕ) := by
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
  rw [profile_types (by decide) (by decide) (by decide) (by decide),hcard]
  simp only [rankTotal,finsum_eq_sum_of_fintype,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hl := j.out.1.rows_lower le_rfl
  have hu := (Submodule.finrank_mono j.out.1.rows_le).trans_eq j.out.1.dim
  split_ifs <;> omega

theorem profile542_of_ranks (h2 : rankTotal 5 4 2 2 = 9394881297)
    (h3 : rankTotal 5 4 2 3 = 474925448) (h4 : rankTotal 5 4 2 4 = 32710915) :
    profileCount [5,4,2] = 9902517660 := by
  rw [profile542_sum,h2,h3,h4]

#print axioms rank_result
#print axioms profile542_of_ranks

end Gruppen2048.Binary.Third.Wide.Minimal
