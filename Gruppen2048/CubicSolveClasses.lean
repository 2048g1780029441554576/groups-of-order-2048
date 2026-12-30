module

public import Gruppen2048.CubicSolve

/-! Bis auf Basiswechsel der letzten Schicht sind die verträglichen und
erzeugenden Paare (S,B) genau die h-dimensionalen Unterräume des
Lösungsraums. Der Basiswechsel ist dabei eindeutig bestimmt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e h : ℕ}

/-- Die verträglichen erzeugenden Paare über einer festen Familie. -/
abbrev SolvePairs (s : Family d e) (h : ℕ) :=
  {p : (Vec e →ₗ[F] Vec h) × ActionData d e h // Compatible s p.1 p.2 ∧ Full p.1 p.2}

/-- Verträgliche erzeugende Paare sind injektive lineare Abbildungen. -/
def solvePairsEquiv (s : Family d e) (h : ℕ) :
    SolvePairs s h ≃
      {g : Module.Dual F (Vec h) →ₗ[F] solveSpace s // Function.Injective g} where
  toFun p := ⟨solveMap p.property.1,solveMap_injective p.property.1 p.property.2⟩
  invFun g := ⟨(solveEquiv d e h).symm ((solveSpace s).subtype.comp g.val),by
    have hp : solvePair ((solveEquiv d e h).symm ((solveSpace s).subtype.comp g.val)).1
        ((solveEquiv d e h).symm ((solveSpace s).subtype.comp g.val)).2 =
        (solveSpace s).subtype.comp g.val := (solveEquiv d e h).apply_symm_apply _
    refine ⟨(compatible_iff_solve _ _ _).mpr ?_,(full_iff_solve _ _).mpr ?_⟩
    · intro f
      rw [hp]
      exact (g.val f).property
    · rw [hp]
      exact Subtype.val_injective.comp g.property⟩
  left_inv _ := rfl
  right_inv g := by
    apply Subtype.ext
    refine LinearMap.ext fun f => Subtype.ext ?_
    exact LinearMap.congr_fun
      ((solveEquiv d e h).apply_symm_apply ((solveSpace s).subtype.comp g.val)) f

/-- Der von allen Funktionalen erzeugte Raum skalarer Lösungen. -/
def solveRange {s : Family d e} (p : SolvePairs s h) : Submodule F (solveSpace s) :=
  LinearMap.range (solveMap p.property.1)

theorem solveRange_finrank {s : Family d e} (p : SolvePairs s h) :
    Module.finrank F (solveRange p) = h := by
  rw [solveRange,LinearMap.finrank_range_of_inj
    (solveMap_injective p.property.1 p.property.2),Subspace.dual_finrank_eq,
    Module.finrank_pi,Fintype.card_fin]

/-- Jeder h-dimensionale Raum skalarer Lösungen tritt auf. -/
theorem solveRange_surjective (s : Family d e) (U : Submodule F (solveSpace s))
    (hU : Module.finrank F U = h) : ∃ p : SolvePairs s h, solveRange p = U := by
  have hd : Module.finrank F (Module.Dual F (Vec h)) = Module.finrank F U := by
    rw [hU,Subspace.dual_finrank_eq,Module.finrank_pi,Fintype.card_fin]
  let a := LinearEquiv.ofFinrankEq _ _ hd
  let g : {g : Module.Dual F (Vec h) →ₗ[F] solveSpace s // Function.Injective g} :=
    ⟨U.subtype.comp a.toLinearMap,Subtype.val_injective.comp a.injective⟩
  refine ⟨(solvePairsEquiv s h).symm g,?_⟩
  have hg : solveMap ((solvePairsEquiv s h).symm g).property.1 = g.val :=
    congrArg Subtype.val ((solvePairsEquiv s h).apply_symm_apply g)
  rw [solveRange,hg]
  change LinearMap.range (U.subtype.comp a.toLinearMap) = U
  rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]

/-- Zwei Paare gehen durch einen Basiswechsel der letzten Schicht auseinander hervor. -/
def SolveRelated {s : Family d e} (p q : SolvePairs s h) : Prop :=
  ∃ Z : Vec h ≃ₗ[F] Vec h, (∀ w, Z (p.val.1 w) = q.val.1 w) ∧
    ∀ x w, Z (p.val.2 x w) = q.val.2 x w

/-- Eine lineare Abbildung ist auf den erzeugenden Werten festgelegt. -/
theorem solve_values_ext {S : Vec e →ₗ[F] Vec h} {B : ActionData d e h} (hf : Full S B)
    {W : Type} [AddCommGroup W] [Module F W] {f g : Vec h →ₗ[F] W}
    (hS : ∀ w, f (S w) = g (S w)) (hB : ∀ x w, f (B x w) = g (B x w)) : f = g := by
  have hle : AddSubgroup.closure (Set.range S ∪ {z | ∃ x w, B x w = z}) ≤
      (f-g).toAddMonoidHom.ker := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ (⟨w,rfl⟩ | ⟨x,w,rfl⟩)
    · exact sub_eq_zero.mpr (hS w)
    · exact sub_eq_zero.mpr (hB x w)
  rw [show AddSubgroup.closure (Set.range S ∪ {z | ∃ x w, B x w = z}) = ⊤ from hf] at hle
  exact LinearMap.ext fun v => sub_eq_zero.mp (hle (AddSubgroup.mem_top v))

/-- Der Basiswechsel der letzten Schicht ist eindeutig bestimmt. -/
theorem solve_change_unique {s : Family d e} {p q : SolvePairs s h}
    {Z Y : Vec h ≃ₗ[F] Vec h}
    (hZ : (∀ w, Z (p.val.1 w) = q.val.1 w) ∧ ∀ x w, Z (p.val.2 x w) = q.val.2 x w)
    (hY : (∀ w, Y (p.val.1 w) = q.val.1 w) ∧ ∀ x w, Y (p.val.2 x w) = q.val.2 x w) :
    Z = Y := by
  apply LinearEquiv.toLinearMap_injective
  exact solve_values_ext p.property.2 (fun w => (hZ.1 w).trans (hY.1 w).symm)
    (fun x w => (hZ.2 x w).trans (hY.2 x w).symm)

private theorem range_le_of_change {s : Family d e} {p q : SolvePairs s h}
    (Z : Vec h →ₗ[F] Vec h) (hS : ∀ w, Z (p.val.1 w) = q.val.1 w)
    (hB : ∀ x w, Z (p.val.2 x w) = q.val.2 x w) : solveRange q ≤ solveRange p := by
  rintro _ ⟨f,rfl⟩
  refine ⟨f.comp Z,Subtype.ext (Prod.ext ?_ ?_)⟩
  · refine LinearMap.ext fun w => funext fun i => ?_
    exact congrArg f (hS w)
  · refine LinearMap.ext fun x => LinearMap.ext fun w => funext fun i => ?_
    exact congrArg f (hB x w)

/-- Gleiche Lösungsräume bedeuten Gleichheit bis auf Basiswechsel der letzten Schicht. -/
theorem solveRange_eq_iff {s : Family d e} (p q : SolvePairs s h) :
    solveRange p = solveRange q ↔ SolveRelated p q := by
  constructor
  · intro he
    have hm (i : Fin h) : ∃ f, solveMap p.property.1 f =
        solveMap q.property.1 (LinearMap.proj i) := by
      have hi : solveMap q.property.1 (LinearMap.proj i) ∈ solveRange p := by
        rw [he]
        exact LinearMap.mem_range_self _ _
      exact hi
    choose f hf using hm
    let Z : Vec h →ₗ[F] Vec h := LinearMap.pi f
    have hS (w : Vec e) : Z (p.val.1 w) = q.val.1 w := by
      funext i
      exact congrFun (LinearMap.congr_fun
        (congrArg (fun t : solveSpace s => t.val.1) (hf i)) w) 0
    have hB (x : Vec d) (w : Vec e) : Z (p.val.2 x w) = q.val.2 x w := by
      funext i
      exact congrFun (LinearMap.congr_fun (LinearMap.congr_fun
        (congrArg (fun t : solveSpace s => t.val.2) (hf i)) x) w) 0
    have hsur : Function.Surjective Z := by
      intro v
      have hle : AddSubgroup.closure
          (Set.range q.val.1 ∪ {z | ∃ x w, q.val.2 x w = z}) ≤ Z.toAddMonoidHom.range := by
        refine (AddSubgroup.closure_le _).mpr ?_
        rintro _ (⟨w,rfl⟩ | ⟨x,w,rfl⟩)
        · exact ⟨_,hS w⟩
        · exact ⟨_,hB x w⟩
      rw [show AddSubgroup.closure
        (Set.range q.val.1 ∪ {z | ∃ x w, q.val.2 x w = z}) = ⊤ from q.property.2] at hle
      exact hle (AddSubgroup.mem_top v)
    exact ⟨LinearEquiv.ofBijective Z ⟨Finite.injective_iff_surjective.mpr hsur,hsur⟩,hS,hB⟩
  · rintro ⟨Z,hS,hB⟩
    refine le_antisymm ?_ (range_le_of_change Z.toLinearMap hS hB)
    refine range_le_of_change Z.symm.toLinearMap (fun w => ?_) (fun x w => ?_)
    · exact (Z.symm_apply_eq).mpr (hS w).symm
    · exact (Z.symm_apply_eq).mpr (hB x w).symm

def solveRel (s : Family d e) (h : ℕ) : Setoid (SolvePairs s h) where
  r := SolveRelated
  iseqv := {
    refl := fun p => (solveRange_eq_iff p p).mp rfl
    symm := fun {p q} hp => (solveRange_eq_iff q p).mp ((solveRange_eq_iff p q).mpr hp).symm
    trans := fun {p q r} hp hq => (solveRange_eq_iff p r).mp
      (((solveRange_eq_iff p q).mpr hp).trans ((solveRange_eq_iff q r).mpr hq)) }

/-- Paare (S,B) modulo GL(h) sind die h-dimensionalen Unterräume von T(q). -/
noncomputable def solveClasses (s : Family d e) (h : ℕ) :
    Quotient (solveRel s h) ≃
      {U : Submodule F (solveSpace s) // Module.finrank F U = h} :=
  Equiv.ofBijective
    (Quotient.lift (fun p => ⟨solveRange p,solveRange_finrank p⟩)
      fun p q hp => Subtype.ext ((solveRange_eq_iff p q).mpr hp))
    (by
      constructor
      · rintro ⟨p⟩ ⟨q⟩ he
        exact Quotient.sound ((solveRange_eq_iff p q).mp (congrArg Subtype.val he))
      · rintro ⟨U,hU⟩
        obtain ⟨p,rfl⟩ := solveRange_surjective s U hU
        exact ⟨Quotient.mk _ p,rfl⟩)

theorem solveClasses_mk (s : Family d e) (p : SolvePairs s h) :
    (solveClasses s h (Quotient.mk _ p)).val = solveRange p := rfl

/-- Die Zahl der Paare ist die Zahl der injektiven Abbildungen. -/
theorem solvePairs_card (s : Family d e) (h : ℕ) :
    Nat.card (SolvePairs s h) =
      Nat.card {g : Module.Dual F (Vec h) →ₗ[F] solveSpace s // Function.Injective g} :=
  Nat.card_congr (solvePairsEquiv s h)

end Gruppen2048.Binary.Third
