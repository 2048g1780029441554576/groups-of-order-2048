module

public import Gruppen2048.QuarticFlatOddForm

/-! A plane in the dual, one extra quadratic generator, a refinement row and a radical mark. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third Third.Pairing

structure Packet (d : ℕ) where
  C : Covec d
  nz : C ≠ 0
  J : Submodule F (Covec d)
  dim : Module.finrank F J = 2
  q : Coeffs d
  outside : q ∉ J.map (pureLinear C)
  p : Coeffs d
  s : F
  inside : p - s • q ∈ J.map (pureLinear C)
  n : Covec d
  allowed :
    (s = 0 ∧ ((∀ x, C x = 0 → n x = 0) ∨ (∀ x, C x = 0 → Scalar.value q x = 0))) ∨
    (s = 1 ∧ ∃ m : Covec d, ∀ x, C x = 0 → Scalar.value q x = m x*m x + n x*m x)

variable {d : ℕ} {a : Base d 3}

def Base.Pattern.packet (b : Base.Pattern a) : Packet d where
  C := a.C
  nz := a.nz
  J := b.plane
  dim := b.plane_two rfl
  q := b.row
  outside := by rw [b.lower_eq]; exact b.outside
  p := b.decoration
  s := b.c b.r b.r
  inside := by
    rw [b.lower_eq]
    rcases scalar_cases (b.c b.r b.r) with h|h
    · rw [h,zero_smul,sub_zero]; exact b.decoration_lower.mpr h
    rw [h,one_smul]; exact b.decoration_row.mpr h
  n := b.n
  allowed := by
    simp only [b.row_value]
    exact b.allowed

namespace Packet

variable (u : Packet d)

def lower := u.J.map (pureLinear u.C)

def rows := u.lower ⊔ Submodule.span F {u.q}

theorem lower_rank : Module.finrank F u.lower = 2 := by
  let a : Base d 0 := ⟨⟨0,linearIndependent_empty_type⟩,u.C,u.nz⟩
  exact (Submodule.equivMapOfInjective _ a.pure_inj u.J).finrank_eq.symm.trans u.dim

theorem rows_rank : Module.finrank F u.rows = 3 :=
  (Submodule.finrank_sup_span_singleton u.outside).trans (congrArg (· + 1) u.lower_rank)

theorem parent : ∃ a : Base d 3, a.C = u.C ∧ middleSpace a.S = u.rows := by
  obtain ⟨s,hs⟩ := middle_all u.rows u.rows_rank
  exact ⟨⟨s,u.C,u.nz⟩,rfl,hs⟩

theorem extract (ha : middleSpace a.S = u.rows) :
    ∃ (l m : Covec 3) (r : Vec 3), a.rowMap l = u.q ∧ a.rowMap m = u.p ∧
      l r = 1 ∧ m r = u.s ∧ ∀ t, t r = 0 ↔ a.rowMap t ∈ u.lower := by
  have he := a.row_space.trans ha
  have hq : u.q ∈ u.rows := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hp : u.p ∈ u.rows := Submodule.mem_sup.mpr ⟨_,u.inside,_,
    Submodule.mem_span_singleton.mpr ⟨u.s,rfl⟩,sub_add_cancel _ _⟩
  obtain ⟨l,hl⟩ := (show u.q ∈ LinearMap.range a.rowMap from he.symm ▸ hq)
  obtain ⟨m,hm⟩ := (show u.p ∈ LinearMap.range a.rowMap from he.symm ▸ hp)
  have hn : l ∉ u.lower.comap a.rowMap := by
    rw [Submodule.mem_comap,hl]; exact u.outside
  obtain ⟨f,hf,h1⟩ := Fold.Flat.exists_separating hn
  obtain ⟨r,hr⟩ := (Module.evalEquiv F (Vec 3)).surjective f
  have hh (t) : f t = t r := by rw [← hr]; rfl
  rw [hh] at h1
  have hz (t) (ht : a.rowMap t ∈ u.lower) : t r = 0 := (hh t).symm.trans (hf t ht)
  refine ⟨l,m,r,hl,hm,h1,?_,fun t => ⟨fun ht => ?_,hz t⟩⟩
  · have h := hz (m-u.s • l) (by rw [map_sub,map_smul,hl,hm]; exact u.inside)
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,h1,mul_one] at h
    exact sub_eq_zero.mp h
  · have h : a.rowMap t ∈ u.rows := he ▸ LinearMap.mem_range_self _ _
    obtain ⟨v,hv,w,hw,ht'⟩ := Submodule.mem_sup.mp h
    obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hc := hz (t-z • l) (by rw [map_sub,map_smul,hl,← ht',add_sub_cancel_right]; exact hv)
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,h1,mul_one,ht] at hc
    rw [← ht',← sub_eq_zero.mp hc,zero_smul,add_zero]
    exact hv

end Packet

end Gruppen2048.Binary.Fourth.Flat
