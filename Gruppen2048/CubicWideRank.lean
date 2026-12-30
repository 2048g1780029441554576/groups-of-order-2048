module

public import Gruppen2048.CubicWideWeights
public import Gruppen2048.CubicIntervalQuot

/-! A single column space before taking the quotient accounts for the
simultaneous shears, the changes of middle lifts and the linear equation.
The affine obstruction is one additional membership test. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Datum

variable {d e h : ℕ}

abbrev Forms (d h : ℕ) := Pair d → Vec h

abbrev movement (A : Datum d e h) : Submodule F (Forms d h) :=
  LinearMap.range (motionMap A.s A.S A.B)

def difference (P : First d) (Z : First h) : Forms d h →ₗ[F] Forms d h where
  toFun a := a - changeColumns P Z a
  map_add' a b := by rw [changeColumns_add]; abel
  map_smul' c a := by
    rcases scalar_cases c with rfl | rfl
    · simp only [zero_smul,RingHom.id_apply,
        show changeColumns P Z 0 = 0 from map_zero (changeColumnsEquiv P Z),sub_self]
    · simp

def system (A : Datum d e h) (P : First d) (Z : First h) : Submodule F (Forms d h) :=
  LinearMap.range (difference P Z) ⊔ movement A

variable (A : Datum d e h) (g : A.stabilizer)

theorem projection (a : Forms d h) :
    (movement A).mkQ (difference g.val.1 g.val.2.2 a) = A.equation g (A.point a) := by
  rw [equation_apply,linearPart_point]
  exact map_sub (movement A).mkQ _ _

theorem projected :
    (LinearMap.range (difference g.val.1 g.val.2.2)).map (movement A).mkQ =
      LinearMap.range (A.equation g) := by
  ext x
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨A.point a,(projection A g a).symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨a,rfl⟩ := A.point_onto y
    exact ⟨_,⟨a,rfl⟩,projection A g a⟩

theorem system_eq : system A g.val.1 g.val.2.2 =
    (LinearMap.range (A.equation g)).comap (movement A).mkQ := by
  rw [← projected,Submodule.comap_map_eq,Submodule.ker_mkQ]
  rfl

theorem system_exp :
    Module.finrank F (LinearMap.ker (A.equation g)) =
      Module.finrank F (Forms d h) - Module.finrank F (system A g.val.1 g.val.2.2) := by
  have hm := Interval.finrank_map_add (movement A) _ (Interval.le_comap (movement A)
    (LinearMap.range (A.equation g)))
  rw [Interval.map_comap] at hm
  erw [← system_eq A g] at hm
  have hq := Submodule.finrank_quotient_add_finrank (movement A)
  change Module.finrank F A.space + Module.finrank F (movement A) =
      Module.finrank F (Forms d h) at hq
  have hk := LinearMap.finrank_range_add_finrank_ker (A.equation g)
  erw [← hq,← hk,← hm,add_right_comm,Nat.add_sub_cancel_left]

theorem obstruction (b : Forms d h) (hb : A.Sends A g.val 0 b) :
    g • (0 : A.space) ∈ LinearMap.range (A.equation g) ↔ b ∈ system A g.val.1 g.val.2.2 := by
  rw [← A.point_zero,(A.smul_iff g _ _).mpr hb,system_eq]
  rfl

open scoped Classical in
theorem term_rank (b : Forms d h) (hb : A.Sends A g.val 0 b) :
    A.term g = if b ∈ system A g.val.1 g.val.2.2 then
      2 ^ (Module.finrank F (Forms d h) - Module.finrank F (system A g.val.1 g.val.2.2))
      else 0 := by
  rw [term,system_exp,obstruction A g b hb]

theorem term_fixed (hf : ∃ x : A.space, g • x = x) :
    A.term g = 2 ^ (Module.finrank F (Forms d h) -
      Module.finrank F (system A g.val.1 g.val.2.2)) := by
  have hh : g • (0 : A.space) ∈ LinearMap.range (A.equation g) := (A.fixed_iff g).mp hf
  rw [term,ite_eq_left hh,system_exp]

#print axioms term_rank
#print axioms term_fixed

end Gruppen2048.Binary.Third.Wide
