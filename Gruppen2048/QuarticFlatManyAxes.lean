module

public import Gruppen2048.QuarticFlatManyEven

/-! Intrinsic radical and factor subspace for a stratum. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many.Data

open Third Third.Pairing

open Module

variable {d e : ℕ} {a : Base d e} (p : Data a)

abbrev kernel := LinearMap.ker (polar p.q)

noncomputable def rank := finrank F (LinearMap.range (polar p.q))

def lower := p.kernel.dualAnnihilator.map a.rowMap

def axes := p.lower.comap (pureLinear a.C)

theorem lower_mem (q : Coeffs d) :
    q ∈ p.lower ↔ ∃ l : Covec e, (∀ w, polar p.q w = 0 → l w = 0) ∧ a.rowMap l = q := by
  simp only [lower,Submodule.mem_map,Submodule.mem_dualAnnihilator,kernel,LinearMap.mem_ker]

theorem lower_le : p.lower ≤ LinearMap.range (pureLinear a.C) := by
  intro q hq
  obtain ⟨l,hl,rfl⟩ := (p.lower_mem q).mp hq
  exact a.divide_rows l fun x hx => hl _ (p.axis x hx)

theorem axes_eq : p.axes.map (pureLinear a.C) = p.lower := by
  rw [axes,Submodule.map_comap_eq,inf_eq_right.mpr p.lower_le]

theorem rank_add : p.rank + finrank F p.kernel = e := by
  rw [rank,kernel,LinearMap.finrank_range_add_finrank_ker,finrank_pi,Fintype.card_fin]

theorem axes_rank : finrank F p.axes = p.rank := by
  have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq p.kernel
  rw [finrank_pi,Fintype.card_fin] at hh
  have he := (Submodule.equivMapOfInjective _ a.pure_inj p.axes).finrank_eq
  rw [p.axes_eq,lower,← (Submodule.equivMapOfInjective _ a.row_inj _).finrank_eq] at he
  rw [he]
  apply Nat.add_left_cancel (n := finrank F p.kernel)
  exact hh.trans ((add_comm _ _).trans p.rank_add).symm

theorem rank_cases (he : e ≤ 5) : p.rank = 2 ∨ p.rank = 4 := by
  have hn : p.rank ≠ 0 := by
    intro hz
    exact p.active (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
  have h : Even p.rank := even_rank (polar p.q) (polar_symm _) (polar_self _)
  have := p.rank_add
  obtain ⟨i,hi⟩ := h
  omega

theorem rank_pos : 0 < p.rank := by
  apply Nat.pos_of_ne_zero
  intro hz
  exact p.active (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))

set_option Elab.async false in
#print axioms rank_cases

end Gruppen2048.Binary.Fourth.Flat.Base.Many.Data
