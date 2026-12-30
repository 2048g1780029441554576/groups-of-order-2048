module

public import Gruppen2048.QuarticFlatJointCatalog

/-! Canonical indices for stable flags using the index of the factor subspace. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

open Third.Pairing

variable {i : Fin d} {z : ℕ} {gs as : List ℕ}

variable {m : ℕ} {ps : Places} {f f' : Flags g r} {js js' : List ℕ}
    {J J' : Submodule F (Covec d)}

variable {ls : List (List ℕ)} {a b : ℕ}

def FlagWord (ls : List (List ℕ)) (f : Flags g r) (z : ℕ) :=
  covecCode f.val.1 = z % 2^d ∧ z / 2^d < ls.length ∧
    factorSpan d ls[z / 2^d]! = factorSpace f

theorem FlagWord.span (h : Catalog d r ls) (hz : FlagWord ls f z) :
    Span (Code.coordinates d) (factorSpace f) ls[z / 2^d]! := by
  rw [← hz.2.2]
  exact (h.entry hz.2.1).1

theorem FlagWord.unique (hx : FlagWord ls f a) (hy : FlagWord ls f' a) : f = f' := by
  have hc : f.val.1 = f'.val.1 :=
    (covecEquiv d).injective (Fin.ext (hx.1.trans hy.1.symm))
  have he := hx.2.2.symm.trans hy.2.2
  refine Subtype.ext (Prod.ext hc (Subtype.ext ?_))
  rw [← factors_image f,← factors_image f',hc,he]

theorem FlagWord.index (h : Catalog d r ls) (hx : FlagWord ls f a) (hy : FlagWord ls f b) :
    a = b := by
  have hi := h.unique hx.2.1 hy.2.1 (hx.2.2.trans hy.2.2.symm)
  exact (Nat.mod_add_div a (2^d)).symm.trans (by rw [← hx.1,hy.1,hi,Nat.mod_add_div])

theorem FlagWord.exists_index (h : Catalog d r ls) (f : Flags g r) : ∃ z, FlagWord ls f z := by
  obtain ⟨j,hj,hJ⟩ := h.covers ⟨factorSpace f,factors_rank f⟩
  let c := covecCode f.val.1
  have hc : c < 2^d := covec_bound _
  refine ⟨c+2^d*j,?_⟩
  rw [FlagWord,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hc,zero_add]
  exact ⟨rfl,hj,hJ⟩

theorem flag_exists (hc : C ≠ 0) (hg : ∀ x, C (g x) = C x)
    (hj : Module.finrank F J = r) (hs : ∀ l ∈ J, pullForm g l ∈ J) :
    ∃ f : Flags g r, f.val.1 = C ∧ factorSpace f = J := by
  let X : Floor d r := ⟨J.map (pureLinear C),
    (Submodule.equivMapOfInjective _ (prod_inj hc) J).finrank_eq.symm.trans hj⟩
  have hh : X.val ≤ products C := by
    rintro _ ⟨l,_,rfl⟩
    exact LinearMap.mem_range_self _ _
  have hx : FloorStable g X := by
    rintro _ ⟨l,hl,rfl⟩
    change advance g (pureLinear C l) ∈ _
    rw [advance_product,pull_char hg]
    exact ⟨_,hs l hl,rfl⟩
  refine ⟨⟨(C,X),hc,hg,hh,hx⟩,rfl,?_⟩
  change (J.map (pureLinear C)).comap (pureLinear C) = J
  exact Submodule.comap_map_eq_of_injective (prod_inj hc) _

end Gruppen2048.Binary.Fourth.Flat.Joint
