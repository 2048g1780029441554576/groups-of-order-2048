module

public import Gruppen2048.ClassTwo
public import Gruppen2048.Scalar

/-!
Für eine letzte Schicht der Dimension eins ist die Zielbasis eindeutig.
Die Nullform ist der einzige Typ, der diese Schicht nicht erzeugt.
-/

@[expose] public section

namespace Gruppen2048.Binary

variable {d : ℕ}

def toScalar (s : Family d 1) : Scalar d :=
  ⟨fun x => quad s x 0, by
    constructor
    · simp [quad_zero]
    · intro x y z
      exact congrFun (quad_polar s x y z) 0⟩

def scalarZero (d : ℕ) : Scalar d := ⟨fun _ => 0, by simp [IsQuad, polar]⟩

theorem scalarClass_ne_zero (s : Family d 1) :
    scalarClass (toScalar s) ≠ scalarClass (scalarZero d) := by
  intro heq
  obtain ⟨b, hb⟩ := (scalarClass_eq _ _).mp heq
  have h : quad s = fun _ => 0 := by
    funext x i
    rw [Fin.eq_zero i]
    exact hb x
  have hz : (1 : Vec 1) ∈ AddSubgroup.closure (Set.range (quad s)) := by
    rw [quad_span]
    exact AddSubgroup.mem_top _
  have hle : AddSubgroup.closure (Set.range (quad s)) ≤ ⊥ := by
    rw [h, AddSubgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    exact AddSubgroup.zero_mem _
  have hi : (1 : Vec 1) = 0 := AddSubgroup.mem_bot.mp (hle hz)
  exact one_ne_zero (congrFun hi 0 : (1 : F) = 0)

theorem basis_one (a : BasisChange 1) (v : Vec 1) : a v = v := by
  have bit (x : F) : x = 0 ∨ x = 1 := by revert x; decide
  have only (x : Vec 1) (hx : x ≠ 0) : x = 1 := by
    have hh : x 0 ≠ 0 := fun h => hx (funext fun i => by rw [Fin.eq_zero i]; exact h)
    funext i
    rw [Fin.eq_zero i]
    exact (bit (x 0)).resolve_left hh
  by_cases hv : v = 0
  · rw [hv, map_zero]
  · exact (only _ (mt a.map_eq_zero_iff.mp hv)).trans (only v hv).symm

theorem scalar_equiv_iff (s t : Family d 1) :
    scalarClass (toScalar s) = scalarClass (toScalar t) ↔ formClass s = formClass t := by
  rw [scalarClass_eq, formClass_eq]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨LinearEquiv.refl _ _, b, fun x => ?_⟩
    funext i
    rw [Fin.eq_zero i]
    exact hb x
  · rintro ⟨a, b, h⟩
    refine ⟨b, fun x => ?_⟩
    have hx := h x
    rw [basis_one] at hx
    exact congrFun hx 0

theorem scalar_covered (q : Scalar d) (h : scalarClass q ≠ scalarClass (scalarZero d)) :
    ∃ s : Family d 1, toScalar s = q := by
  have h1 : ∃ x, q.val x = 1 := by
    by_contra! hnone
    apply h
    apply congrArg scalarClass
    apply Subtype.ext
    funext x
    have bit : ∀ t : F, t ≠ 1 → t = 0 := by decide
    exact bit _ (hnone x)
  obtain ⟨y, hy⟩ := h1
  let f : Vec d → Vec 1 := fun x _ => q.val x
  have hz : f 0 = 0 := funext (fun _ => q.property.1)
  have hs : AddSubgroup.closure (Set.range f) = ⊤ := by
    apply (AddSubgroup.eq_top_iff' _).mpr
    intro v
    apply AddSubgroup.subset_closure
    have bit : ∀ t : F, t = 0 ∨ t = 1 := by decide
    rcases bit (v 0) with hv | hv
    · exact ⟨0, funext fun i => by rw [Fin.eq_zero i]; exact q.property.1.trans hv.symm⟩
    · exact ⟨y, funext fun i => by rw [Fin.eq_zero i]; exact hy.trans hv.symm⟩
  obtain ⟨s, he⟩ := quad_complete f hz
    (fun x w z => funext (fun _ => q.property.2 x w z)) hs
  exact ⟨s, Subtype.ext (funext (fun x => congrFun (congrFun he x) 0))⟩

theorem scalar_count (d : ℕ) :
    Nat.card (FormTypes d 1) = Nat.card (ScalarTypes d) - 1 := by
  classical
  let z := scalarClass (scalarZero d)
  let f : FormTypes d 1 → {q : ScalarTypes d // ¬ q = z} :=
    Quotient.lift (fun s => ⟨scalarClass (toScalar s), scalarClass_ne_zero s⟩)
      (fun s t h => Subtype.ext ((scalar_equiv_iff _ _).mpr (Quotient.sound h)))
  have hb : Function.Bijective f := by
    constructor
    · intro u v
      refine Quotient.inductionOn₂ u v ?_
      intro s t h
      exact (scalar_equiv_iff s t).mp (congrArg Subtype.val h)
    · rintro ⟨c, hc⟩
      obtain ⟨q, rfl⟩ := Quotient.exists_rep c
      obtain ⟨s, rfl⟩ := scalar_covered q hc
      exact ⟨formClass s, rfl⟩
  let := Fintype.ofFinite (ScalarTypes d)
  rw [Nat.card_congr (Equiv.ofBijective f hb), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.card_eq_fintype_card]

end Gruppen2048.Binary
