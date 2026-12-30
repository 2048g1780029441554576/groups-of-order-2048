module

public import Gruppen2048.CubicWideExchange

/-! Each stable sheet induces its unique change on the minimal base.
Only these changes contribute to the mass of its solution plane. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d e r h : ℕ} {a : Base d r h} {g : Changes d h}

theorem FixedSheets.stable (x : FixedSheets a e g) : g • a = a := by
  have hh := x.property.1.smul g
  rw [← smul_base,x.property.2] at hh
  exact hh.unique x.property.1

theorem FixedSheets.full (x : FixedSheets a e g) : a.rows = a.E :=
  x.property.1.rows.trans x.property.1.2.symm

def exterior (A : Datum d r h) (g : A.stabilizer) : Changes d h := (g.val.1,g.val.2.2)

theorem exterior_inj (A : Datum d r h) : Function.Injective (exterior A) := by
  intro g k he
  exact first_inj A (Subtype.ext (congrArg (fun u : Changes d h => u.1) he))

theorem exterior_stable (A : Datum d r h) (g : A.stabilizer) :
    exterior A g • forget A = forget A :=
  (move_iff _ _ _).mpr ⟨g.val.2.1,g.property⟩

noncomputable def extTerm (A : Datum d r h) (e : ℕ) (g : A.stabilizer) : ℕ :=
  Nat.card (FixedSheets (forget A) e (exterior A g))

theorem extTerm_zero (A : Datum d r h) (e : ℕ) (g : A.stabilizer)
    (hn : (forget A).rows ≠ (forget A).E) : extTerm A e g = 0 := by
  have : IsEmpty (FixedSheets (forget A) e (exterior A g)) := ⟨fun x => hn x.full⟩
  exact Nat.card_of_isEmpty

theorem extensionMass_terms (A : Datum d r h) (e : ℕ) [Fintype A.stabilizer] :
    extensionMass (forget A) e = ∑ g, extTerm A e g := by
  classical
  let := bases d
  let := bases h
  let f : A.stabilizer ↪ Changes d h := ⟨exterior A,exterior_inj A⟩
  rw [extensionMass_eq,finsum_eq_sum_of_fintype,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)) ?_,Finset.sum_map]
  · rfl
  · intro g _ hn
    have : IsEmpty (FixedSheets (forget A) e g) := ⟨fun x => by
      obtain ⟨Q,hQ⟩ := (move_iff A A g).mp x.stable
      exact hn (Finset.mem_map.mpr ⟨⟨(g.1,Q,g.2),hQ⟩,Finset.mem_univ _,rfl⟩)⟩
    exact Nat.card_of_isEmpty

theorem extTerm_transport {A D : Datum d r h} {c : Changes3 d r h} (p : A.Admits D c)
    (e : ℕ) (g : A.stabilizer) : extTerm A e g = extTerm D e (transport p g) := by
  let u : Changes d h := (c.1,c.2.2)
  have hu : u • forget A = forget D := (move_iff _ _ _).mpr ⟨c.2.1,p⟩
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (MulAction.toPerm u) ?_
  intro x
  change Fits (forget A) x.1 ∧ exterior A g • x = x ↔
    Fits (forget D) (u • x).1 ∧ (u * exterior A g * u⁻¹) • (u • x) = u • x
  rw [smul_base,mul_smul,inv_smul_smul,mul_smul,← hu]
  refine and_congr ⟨fun hh => hh.smul u,fun hh => ?_⟩ (MulAction.toPerm u).injective.eq_iff.symm
  simpa only [inv_smul_smul] using hh.smul u⁻¹

#print axioms extensionMass_terms
#print axioms extTerm_transport

end Gruppen2048.Binary.Third.Wide
