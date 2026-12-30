module

public import Gruppen2048.QuarticFlatPolar

/-! In dimension three the nonzero alternating form has a unique nonzero radical vector. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d : ℕ} {a : Base d 3} {j : a.Q → a.Q → F}

theorem one_radical (D : Vec 3 →ₗ[F] Covec 3) (ha : ∀ x, D x x = 0)
    (hs : ∀ x y, D x y = D y x) (hn : D ≠ 0) :
    ∃ r : Vec 3, r ≠ 0 ∧ ∀ x, D x = 0 ↔ x = 0 ∨ x = r := by
  obtain ⟨u,v,h⟩ : ∃ u v, D u v = 1 := by
    by_contra! h
    exact hn (LinearMap.ext fun u => LinearMap.ext fun v => (scalar_cases _).resolve_right (h u v))
  let p : Vec 3 →ₗ[F] Vec 2 := LinearMap.pi (fun i => if i = 0 then D v else D u)
  have he (x : Vec 2) : p (x 0 • u + x 1 • v) = x := by
    funext i
    fin_cases i <;> simp [p,ha,h,hs v u]
  have ho : Function.Surjective p := fun x => ⟨_,he x⟩
  have hc : Nat.card (LinearMap.ker p) = 2 := by
    have hh := p.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ho,finrank_top,Module.finrank_pi,Module.finrank_pi,
      Fintype.card_fin,Fintype.card_fin] at hh
    rw [Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod,show Module.finrank F (LinearMap.ker p) = 1 by omega]
    rfl
  have hex : ∃ r : LinearMap.ker p, r ≠ 0 := by
    by_contra! hh
    have : Subsingleton (LinearMap.ker p) := ⟨fun x y => (hh x).trans (hh y).symm⟩
    rw [Nat.card_unique] at hc
    contradiction
  obtain ⟨r,hr⟩ := hex
  have hr0 : r.val ≠ 0 := fun h => hr (Subtype.ext h)
  let f : F → LinearMap.ker p := fun t => t • r
  have hi : Function.Injective f := by
    intro x y he
    rcases scalar_cases x with rfl|rfl <;> rcases scalar_cases y with rfl|rfl <;>
      simp [f,hr,Ne.symm hr] at he ⊢
  have hf := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi,by rw [hc,Nat.card_zmod]⟩).surjective
  have hr' : D r.val = 0 := by
    have hu : D r.val u = 0 := by
      rw [hs]
      have h := congrFun (LinearMap.mem_ker.mp r.property) 1
      simpa [p] using h
    have hv : D r.val v = 0 := by
      rw [hs]
      have h := congrFun (LinearMap.mem_ker.mp r.property) 0
      simpa [p] using h
    apply LinearMap.ext
    intro y
    let x := (p y) 0 • u + (p y) 1 • v
    have hx : p (y-x) = 0 := by rw [map_sub,show p x = p y from he _,sub_self]
    obtain ⟨t,ht⟩ := hf ⟨y-x,hx⟩
    have ht' : t • r.val = y-x := congrArg Subtype.val ht
    rw [← sub_add_cancel y x,← ht']
    simp [x,hu,hv,ha]
  refine ⟨r.val,hr0,fun x => ⟨fun hx => ?_,?_⟩⟩
  · have hp : p x = 0 := by
      funext i
      fin_cases i <;> simp [p,hs v x,hs u x,hx]
    obtain ⟨t,ht⟩ := hf ⟨x,hp⟩
    have ht' : t • r.val = x := congrArg Subtype.val ht
    rcases scalar_cases t with rfl|rfl
    · exact Or.inl (ht'.symm.trans (zero_smul _ _))
    exact Or.inr (ht'.symm.trans (one_smul _ _))
  · rintro (rfl|rfl)
    · exact map_zero _
    exact hr'

theorem axis_three (h : a.Law j) (hn : a.Strong j) :
    ∃ r : Vec 3, r ≠ 0 ∧ (∀ w, a.pair j r w = 0) ∧
      ∀ v, a.C v = 0 → quad a.S v = 0 ∨ quad a.S v = r := by
  obtain ⟨r,hr,he⟩ := one_radical (alternating h) (alternating_diag h)
    (fun x y => pair_swap x y) (alternating_nonzero h hn)
  exact ⟨r,hr,fun w => LinearMap.congr_fun ((he _).mpr (Or.inr rfl)) w,
    fun v hv => (he _).mp (square_radical h v hv)⟩

end Gruppen2048.Binary.Fourth.Flat.Base
