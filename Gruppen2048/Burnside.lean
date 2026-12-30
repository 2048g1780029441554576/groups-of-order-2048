module

public import Gruppen2048.AllMaps
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
Gemeinsame Wirkung der beiden allgemeinen linearen Gruppen auf sämtlichen
quadratischen Abbildungen. Der Fixpunktbeitrag ist die Anzahl der Lösungen
einer linearen Gleichung im Raum der quadratischen Abbildungen.
-/

@[expose] public section

namespace Gruppen2048.Binary

abbrev Changes (d k : ℕ) := BasisChange d × BasisChange k

variable {d k : ℕ}

theorem finite_basis (d : ℕ) : Finite (BasisChange d) :=
  Finite.of_injective (fun a : BasisChange d => (a : Vec d → Vec d)) DFunLike.coe_injective

@[instance_reducible] noncomputable def bases (d : ℕ) : Fintype (BasisChange d) :=
  @Fintype.ofFinite _ (finite_basis d)

def changeMap (g : Changes d k) (q : AllMaps d k) : AllMaps d k :=
  ⟨fun x => g.2 (q.val (g.1.symm x)), by
    refine ⟨by simp [q.property.1], ?_⟩
    intro x y z
    simp only [map_add]
    simpa only [map_sub, map_add] using
      congrArg g.2 (q.property.2 (g.1.symm x) (g.1.symm y) (g.1.symm z))⟩

instance changeAction : MulAction (Changes d k) (AllMaps d k) where
  smul := changeMap
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem change_iff (g : Changes d k) (q r : AllMaps d k) :
    g • q = r ↔ ∀ x, g.2 (q.val x) = r.val (g.1 x) := by
  constructor
  · rintro rfl x
    change _ = g.2 (q.val (g.1.symm (g.1 x)))
    rw [g.1.symm_apply_apply]
  · intro h
    apply Subtype.ext
    funext x
    change g.2 (q.val (g.1.symm x)) = _
    rw [h, g.1.apply_symm_apply]

theorem orbit_relation (d k : ℕ) : MulAction.orbitRel (Changes d k) (AllMaps d k) = allRel d k := by
  apply Setoid.ext
  intro q r
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact (allRel d k).symm (show allRel d k r q from ⟨g.2, g.1, (change_iff _ _ _).mp hg⟩)
  · intro h
    obtain ⟨a, b, he⟩ := (show ∃ (a : BasisChange k) (b : BasisChange d),
      ∀ x, a (r.val x) = q.val (b x) from (allRel d k).symm h)
    exact ⟨(b,a), (change_iff _ _ _).mpr he⟩

noncomputable def fixed (b : BasisChange d) (a : BasisChange k) : ℕ :=
  Nat.card {q : AllMaps d k // ∀ x, a (q.val x) = q.val (b x)}

theorem fixed_eq (g : Changes d k) :
    fixed g.1 g.2 = Nat.card (MulAction.fixedBy (AllMaps d k) g) := by
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun q => (change_iff g q q).symm))

noncomputable def mass (d k : ℕ) : ℕ :=
  let := bases d
  let := bases k
  ∑ b : BasisChange d, ∑ a : BasisChange k, fixed b a

theorem burnside (d k : ℕ) :
    mass d k = Nat.card (AllTypes d k) * (frames d d * frames k k) := by
  classical
  let := bases d
  let := bases k
  let := Fintype.ofFinite (AllMaps d k)
  let := Fintype.ofFinite (Quotient (MulAction.orbitRel (Changes d k) (AllMaps d k)))
  have h : mass d k = ∑ g : Changes d k, fixed g.1 g.2 :=
    (Fintype.sum_prod_type (fun g : Changes d k => fixed g.1 g.2)).symm
  rw [h, ← basis_count, ← basis_count, ← Nat.card_prod, AllTypes, ← orbit_relation]
  simp only [fixed_eq, Nat.card_eq_fintype_card]
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Changes d k) (AllMaps d k)

theorem all_types_of_mass {n : ℕ} (hm : mass d k = n * (frames d d * frames k k)) :
    Nat.card (AllTypes d k) = n := by
  have pos (j : ℕ) : 0 < frames j j := by
    let := finite_basis j
    rw [← basis_count]
    exact Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pos _) (pos _)) ((burnside d k).symm.trans hm)

end Gruppen2048.Binary
