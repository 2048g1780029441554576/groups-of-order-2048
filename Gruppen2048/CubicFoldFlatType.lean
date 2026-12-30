module

public import Gruppen2048.CubicFoldCover
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Flache und gespaltene Unterräume von `Covec d × F`.

Ein Unterraum `L` heißt flach, wenn seine zweite Koordinate verschwindet, und
gespalten, wenn er den Vektor `(0,1)` enthält. Beide Typen werden durch die
Basis `base L = {x | (x,0) ∈ L}` klassifiziert. Die Dimension von `L` ist im
flachen Fall die der Basis, sonst ist sie um genau eins größer. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Flat

open Gruppen2048.Binary.Third.Interval

variable {d : ℕ}

def flat (L : Submodule F (Target d)) : Prop := ∀ p ∈ L, p.2 = 0

def splitOff (L : Submodule F (Target d)) : Prop := ((0,1) : Target d) ∈ L

def base (L : Submodule F (Target d)) : Submodule F (Covec d) :=
  L.comap (LinearMap.inl F (Covec d) F)

theorem mem_base (L : Submodule F (Target d)) (x : Covec d) :
    x ∈ base L ↔ ((x, 0) : Target d) ∈ L := Iff.rfl

/-! ### Dimension im flachen Fall -/

/-- Ein flacher Unterraum ist über die erste Koordinate linear isomorph
zu seiner Basis. -/
noncomputable def flatLin (L : Submodule F (Target d)) (h : flat L) :
    L ≃ₗ[F] base L where
  toFun p := ⟨p.1.1, by
    have e : ((p.1.1, 0) : Target d) = p.1 := Prod.ext rfl (h p.1 p.2).symm
    refine (mem_base L p.1.1).2 ?_
    rw [e]
    exact p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨((x.1, 0) : Target d), (mem_base L x.1).1 x.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (h p.1 p.2).symm)
  right_inv _ := rfl

theorem dim_flat (L : Submodule F (Target d)) (h : flat L) :
    Module.finrank F L = Module.finrank F (base L) :=
  (flatLin L h).finrank_eq

/-! ### Dimension im nicht flachen Fall -/

/-- Ein nicht flacher Unterraum enthält einen Vektor der Höhe eins. -/
theorem exists_top (L : Submodule F (Target d)) (h : ¬ flat L) :
    ∃ x : Covec d, (x, (1 : F)) ∈ L := by
  by_contra hn
  apply h
  intro p hp
  have hs : p.2 = 0 ∨ p.2 = 1 := scalar_cases p.2
  rcases hs with h0 | h1
  · exact h0
  · refine (hn ⟨p.1, ?_⟩).elim
    have e : ((p.1, 1) : Target d) = p := Prod.ext rfl h1.symm
    rw [e]
    exact hp

/-- Mit einem Vektor `(x,1)` lässt sich jedes Element von `L` in die Basis
absenken. -/
theorem lower_mem (L : Submodule F (Target d)) {x : Covec d}
    (hx : ((x, 1) : Target d) ∈ L) {p : Target d} (hp : p ∈ L) :
    p.1 - p.2 • x ∈ base L := by
  have h : p - p.2 • ((x, 1) : Target d) ∈ L :=
    L.sub_mem hp (L.smul_mem p.2 hx)
  have e : p - p.2 • ((x, 1) : Target d) = ((p.1 - p.2 • x, 0) : Target d) :=
    Prod.ext (by simp) (by simp)
  refine (mem_base L _).2 ?_
  rw [← e]
  exact h

/-- Umgekehrt lässt sich jedes Basiselement auf jede Höhe `c` anheben. -/
theorem lift_mem (L : Submodule F (Target d)) {x : Covec d}
    (hx : ((x, 1) : Target d) ∈ L) {y : Covec d} (hy : y ∈ base L) (c : F) :
    ((y + c • x, c) : Target d) ∈ L := by
  have h : ((y, 0) : Target d) + c • ((x, 1) : Target d) ∈ L :=
    L.add_mem ((mem_base L y).1 hy) (L.smul_mem c hx)
  have e : ((y, 0) : Target d) + c • ((x, 1) : Target d)
      = ((y + c • x, c) : Target d) :=
    Prod.ext (by simp) (by simp)
  rw [← e]
  exact h

/-- Die Wahl eines Vektors `(x,1)` in `L` zerlegt `L` in Basis und Höhe. -/
noncomputable def raisedLin (L : Submodule F (Target d)) (x : Covec d)
    (hx : ((x, 1) : Target d) ∈ L) : (base L × F) ≃ₗ[F] L where
  toFun q := ⟨((q.1.1 + q.2 • x, q.2) : Target d), lift_mem L hx q.1.2 q.2⟩
  map_add' q q' := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change (q.1.1 + q'.1.1) + (q.2 + q'.2) • x
      = (q.1.1 + q.2 • x) + (q'.1.1 + q'.2 • x)
    rw [add_smul]
    exact add_add_add_comm _ _ _ _
  map_smul' a q := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change a • q.1.1 + (a * q.2) • x = a • (q.1.1 + q.2 • x)
    rw [smul_add, mul_smul]
  invFun p := (⟨p.1.1 - p.1.2 • x, lower_mem L hx p.2⟩, p.1.2)
  left_inv q := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change q.1.1 + q.2 • x - q.2 • x = q.1.1
    exact add_sub_cancel_right _ _
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change p.1.1 - p.1.2 • x + p.1.2 • x = p.1.1
    exact sub_add_cancel _ _

theorem covec_finite (d : ℕ) : Finite (Covec d) :=
  Finite.of_injective (fun m : Covec d => (m : Vec d → F)) DFunLike.coe_injective

private theorem add_dim (V : Type) [AddCommGroup V] [Module F V] [Module.Finite F V] :
    Module.finrank F (V × F) = Module.finrank F V + 1 := by
  rw [Module.finrank_prod, Module.finrank_self]

theorem dim_raised (L : Submodule F (Target d)) (h : ¬ flat L) :
    Module.finrank F L = Module.finrank F (base L) + 1 := by
  obtain ⟨x, hx⟩ := exists_top L h
  have hc : Finite (Covec d) := covec_finite d
  have hb : Finite (base L) :=
    Finite.of_injective (fun y : base L => y.1) Subtype.val_injective
  have hm : Module.Finite F (base L) := inferInstance
  have e := (raisedLin L x hx).finrank_eq
  exact e.symm.trans (add_dim (base L))

/-! ### Flache Unterräume -/

/-- Der flache Unterraum `U × 0` über `U`. -/
def flatLift (U : Submodule F (Covec d)) : Submodule F (Target d) where
  carrier := {p | p.1 ∈ U ∧ p.2 = 0}
  zero_mem' := ⟨U.zero_mem, rfl⟩
  add_mem' := by
    rintro p q ⟨hp, hp0⟩ ⟨hq, hq0⟩
    refine ⟨U.add_mem hp hq, ?_⟩
    change p.2 + q.2 = 0
    rw [hp0, hq0, add_zero]
  smul_mem' := by
    rintro c p ⟨hp, hp0⟩
    refine ⟨U.smul_mem c hp, ?_⟩
    change c * p.2 = 0
    rw [hp0, mul_zero]

theorem mem_flatLift (U : Submodule F (Covec d)) (p : Target d) :
    p ∈ flatLift U ↔ p.1 ∈ U ∧ p.2 = 0 := Iff.rfl

theorem flat_flatLift (U : Submodule F (Covec d)) : flat (flatLift U) :=
  fun p hp => ((mem_flatLift U p).1 hp).2

theorem base_flatLift (U : Submodule F (Covec d)) : base (flatLift U) = U := by
  apply Submodule.ext
  intro x
  constructor
  · intro h
    exact ((mem_flatLift U _).1 ((mem_base _ x).1 h)).1
  · intro h
    exact (mem_base _ x).2 ((mem_flatLift U _).2 ⟨h, rfl⟩)

theorem flatLift_base (L : Submodule F (Target d)) (h : flat L) :
    flatLift (base L) = L := by
  apply Submodule.ext
  intro p
  constructor
  · intro hp
    obtain ⟨h1, h2⟩ := (mem_flatLift _ p).1 hp
    have h3 : ((p.1, 0) : Target d) ∈ L := (mem_base L p.1).1 h1
    have e : ((p.1, 0) : Target d) = p := Prod.ext rfl h2.symm
    rw [e] at h3
    exact h3
  · intro hp
    have h2 : p.2 = 0 := h p hp
    have e : ((p.1, 0) : Target d) = p := Prod.ext rfl h2.symm
    refine (mem_flatLift _ p).2 ⟨(mem_base L p.1).2 ?_, h2⟩
    rw [e]
    exact hp

/-- Flache Unterräume der Dimension `r` entsprechen genau den Unterräumen
der Dimension `r` im Dualraum. -/
noncomputable def flatEquiv (d r : ℕ) :
    {L : Submodule F (Target d) // Module.finrank F L = r ∧ flat L} ≃
      {U : Submodule F (Covec d) // Module.finrank F U = r} where
  toFun L := ⟨base L.1, (dim_flat L.1 L.2.2).symm.trans L.2.1⟩
  invFun U := ⟨flatLift U.1, by
    have hU : Module.finrank F U.1 = r := U.2
    refine ⟨(dim_flat _ (flat_flatLift U.1)).trans ?_, flat_flatLift U.1⟩
    rw [base_flatLift]
    exact hU⟩
  left_inv L := Subtype.ext (flatLift_base L.1 L.2.2)
  right_inv U := Subtype.ext (base_flatLift U.1)

/-! ### Gespaltene Unterräume -/

/-- Der gespaltene Unterraum `U × F` über `U`. -/
def splitLift (U : Submodule F (Covec d)) : Submodule F (Target d) :=
  U.comap (LinearMap.fst F (Covec d) F)

theorem mem_splitLift (U : Submodule F (Covec d)) (p : Target d) :
    p ∈ splitLift U ↔ p.1 ∈ U := Iff.rfl

theorem splitOff_splitLift (U : Submodule F (Covec d)) :
    splitOff (splitLift U) :=
  (mem_splitLift U ((0, 1) : Target d)).2 U.zero_mem

/-- Gespaltene Unterräume sind niemals flach. -/
theorem not_flat_of_splitOff (L : Submodule F (Target d)) (h : splitOff L) :
    ¬ flat L := by
  intro hf
  have h1 : (1 : F) = 0 := hf ((0, 1) : Target d) h
  exact one_ne_zero h1

theorem base_splitLift (U : Submodule F (Covec d)) : base (splitLift U) = U := by
  apply Submodule.ext
  intro x
  constructor
  · intro h
    exact (mem_splitLift U _).1 ((mem_base _ x).1 h)
  · intro h
    exact (mem_base _ x).2 ((mem_splitLift U _).2 h)

theorem splitLift_base (L : Submodule F (Target d)) (h : splitOff L) :
    splitLift (base L) = L := by
  have ht : ((0, 1) : Target d) ∈ L := h
  apply Submodule.ext
  intro p
  constructor
  · intro hp
    have h1 : p.1 ∈ base L := (mem_splitLift _ p).1 hp
    have h2 := lift_mem L ht h1 p.2
    rw [smul_zero, add_zero] at h2
    exact h2
  · intro hp
    have h1 := lower_mem L ht hp
    rw [smul_zero, sub_zero] at h1
    exact (mem_splitLift _ p).2 h1

/-- Gespaltene Unterräume der Dimension `r+1` entsprechen genau den
Unterräumen der Dimension `r` im Dualraum. -/
noncomputable def splitEquiv (d r : ℕ) :
    {L : Submodule F (Target d) // Module.finrank F L = r+1 ∧ splitOff L} ≃
      {U : Submodule F (Covec d) // Module.finrank F U = r} where
  toFun L := ⟨base L.1, Nat.add_right_cancel
    ((dim_raised L.1 (not_flat_of_splitOff L.1 L.2.2)).symm.trans L.2.1)⟩
  invFun U := ⟨splitLift U.1, by
    have hU : Module.finrank F U.1 = r := U.2
    have hs : splitOff (splitLift U.1) := splitOff_splitLift U.1
    refine ⟨(dim_raised _ (not_flat_of_splitOff _ hs)).trans ?_, hs⟩
    rw [base_splitLift, hU]⟩
  left_inv L := Subtype.ext (splitLift_base L.1 L.2.2)
  right_inv U := Subtype.ext (base_splitLift U.1)

end Gruppen2048.Binary.Third.Pairing.Fold.Flat
