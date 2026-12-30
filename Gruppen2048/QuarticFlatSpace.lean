module

public import Gruppen2048.QuarticFlatScalar

/-! The quotient of quadratic coefficients that parametrizes one fibre. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third Third.Pairing

variable {d e : ℕ} {a : Base d e} (b : Pattern a)

def row : Coeffs d := middleMap a.S (fromField.comp b.l)

def operator : Covec d →ₗ[F] Coeffs d :=
  if b.c b.r b.r = 0 then pureLinear b.n else lineLinear b.n

def moves : Submodule F (Coeffs d) :=
  LinearMap.range (pureLinear a.C) ⊔ LinearMap.range b.operator

def space : Submodule F (Coeffs d) := b.moves ⊔ Submodule.span F {b.row}

theorem row_value (x) : Scalar.value b.row x = b.l (quad a.S x) := by
  rw [row,Scalar.value,middle_diag]; rfl

theorem op_value (t : Covec d) (x) :
    Scalar.value (b.operator t) x = b.c b.r b.r * t x * t x + b.n x * t x := by
  rw [operator]
  split
  next h => rw [Scalar.pure,h,zero_mul,zero_mul,zero_add]
  next h =>
    rw [lineLinear_apply,Scalar.value,lineForm_diag,toField_from,
      (scalar_cases _).resolve_left h,one_mul,Single.scalar_square]

theorem moves_iff (z : Coeffs d) :
    z ∈ b.moves ↔ ∃ t : Covec d, ∀ x, a.C x = 0 →
      Scalar.value z x = b.c b.r b.r * t x * t x + b.n x * t x := by
  rw [moves,Submodule.mem_sup]
  constructor
  · rintro ⟨u,hu,_,⟨t,rfl⟩,rfl⟩
    exact ⟨t,fun x hx => by
      rw [Scalar.add,(Scalar.vanish_iff a u).mpr hu x hx,zero_add,b.op_value]⟩
  rintro ⟨t,ht⟩
  exact ⟨z-b.operator t,(Scalar.vanish_iff a _).mp fun x hx => by
    rw [Scalar.sub,ht x hx,b.op_value,sub_self],_,⟨t,rfl⟩,sub_add_cancel _ _⟩

theorem space_iff (z : Coeffs d) :
    z ∈ b.space ↔ ∃ (t : Covec d) (c : F), ∀ x, a.C x = 0 →
      Scalar.value z x = (b.c b.r b.r * t x * t x + b.n x * t x) + c*b.l (quad a.S x) := by
  rw [space,Submodule.mem_sup]
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨t,ht⟩ := (b.moves_iff u).mp hu
    exact ⟨t,c,fun x hx => by rw [Scalar.add,ht x hx,Scalar.scale,row_value]⟩
  rintro ⟨t,c,ht⟩
  exact ⟨z-c • b.row,(b.moves_iff _).mpr ⟨t,fun x hx => by
    rw [Scalar.sub,ht x hx,Scalar.scale,row_value,add_sub_cancel_right]⟩,
    _,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel _ _⟩

theorem row_mem_of_high (hs : b.c b.r b.r = 1) : b.row ∈ b.moves := by
  rcases b.allowed with ⟨h,_⟩|⟨_,m,hm⟩
  · exact absurd (h.symm.trans hs) zero_ne_one
  exact (b.moves_iff _).mpr ⟨m,fun x hx => by rw [row_value,hm x hx,hs,one_mul]⟩

theorem row_mem_of_low (hs : b.c b.r b.r = 0)
    (hn : ∃ v, a.C v = 0 ∧ b.n v = 1) : b.row ∈ LinearMap.range (pureLinear a.C) := by
  obtain ⟨v,hv,he⟩ := hn
  rcases b.allowed with ⟨_,h|h⟩|⟨h,_⟩
  · exact absurd ((h v hv).symm.trans he) zero_ne_one
  · exact (Scalar.vanish_iff a _).mp (fun x hx => (row_value b x).trans (h x hx))
  exact absurd (hs.symm.trans h) zero_ne_one

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
