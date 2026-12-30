module

public import Gruppen2048.QuarticFlatPacketMass

/-! Reduce the weights in the four cases to ranks of products, line forms and a single extra row. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Packet

open Third Third.Pairing

variable {d : ℕ} (u : Packet d)

def products : Submodule F (Coeffs d) := LinearMap.range (pureLinear u.C)

def lineSpace : Submodule F (Coeffs d) := u.products ⊔ LinearMap.range (lineLinear u.n)

def doubleSpace : Submodule F (Coeffs d) := u.products ⊔ LinearMap.range (pureLinear u.n)

theorem high (hs : u.s = 1) : u.q ∈ u.lineSpace ∧ u.space = u.lineSpace := by
  obtain ⟨a,b,rfl⟩ := u.realize
  change b.c b.r b.r = 1 at hs
  have he : b.packet.lineSpace = b.moves := by
    change _ = _ ⊔ LinearMap.range b.operator
    rw [Base.Pattern.operator,ite_eq_right (by rw [hs]; exact one_ne_zero)]
    rfl
  change b.row ∈ _ ∧ b.space = _
  rw [he]
  have h := b.row_mem_of_high hs
  exact ⟨h,sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h))⟩

theorem low (hs : u.s = 0) (hn : ∃ v, u.C v = 0 ∧ u.n v = 1) :
    u.q ∈ u.products ∧ u.space = u.doubleSpace := by
  obtain ⟨a,b,rfl⟩ := u.realize
  change b.c b.r b.r = 0 at hs
  have he : b.packet.doubleSpace = b.moves := by
    change _ = _ ⊔ LinearMap.range b.operator
    rw [Base.Pattern.operator,ite_eq_left hs]
    rfl
  change b.row ∈ _ ∧ b.space = _
  rw [he]
  have h := b.row_mem_of_low hs hn
  exact ⟨h,sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (show b.row ∈ b.moves from Submodule.mem_sup_left h)))⟩

theorem free (hs : u.s = 0) (hn : ∀ v, u.C v = 0 → u.n v = 0) :
    u.space = u.products ⊔ Submodule.span F {u.q} := by
  obtain ⟨a,b,rfl⟩ := u.realize
  have he : LinearMap.range (pureLinear b.n) ≤ LinearMap.range (pureLinear a.C) := by
    rintro _ ⟨l,rfl⟩
    exact (Scalar.vanish_iff a _).mp fun v hv => by rw [Scalar.pure,
      show b.n v = 0 from hn v hv,zero_mul]
  change b.space = LinearMap.range (pureLinear a.C) ⊔ Submodule.span F {b.row}
  change b.c b.r b.r = 0 at hs
  rw [Base.Pattern.space,Base.Pattern.moves,Base.Pattern.operator,ite_eq_left hs,sup_eq_left.mpr he]

theorem rank_weight (g : BasisChange d) :
    u.weight g = 2 ^ (Module.finrank F (Coeffs d) -
      Module.finrank F (u.space ⊔ LinearMap.range (changeCoeffs g 1 - LinearMap.id) : Submodule F (Coeffs d))) := by
  let V := u.space ⊔ LinearMap.range (changeCoeffs g 1 - LinearMap.id)
  have he := V.finrank_quotient_add_finrank
  exact congrArg (2^·) (show Module.finrank F (Coeffs d ⧸ V) =
    Module.finrank F (Coeffs d) - Module.finrank F V by omega)

end Gruppen2048.Binary.Fourth.Flat.Packet
