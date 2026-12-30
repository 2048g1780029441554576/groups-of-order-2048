module

public import Gruppen2048.LayerOrbComplete
public import Gruppen2048.LayerOrbOrders

/-! Bei ausgeschöpfter Dimension hebt sich jeder untere Wechsel.
Damit erübrigen sich für diese Stufe die Tests einzelner Matrizen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Wide

namespace Orb

variable {d e h k : ℕ} {a b : Frame d e h k} {A : Datum d e h} {P : First d}

theorem lift_upper (hd : Module.finrank F (allowed a.1) ≤ k) :
    Link a b P ↔ LowerLink a.1 b.1 P := by
  constructor
  · rintro ⟨Q,Z,_,hg,_,_⟩
    exact ⟨Q,Z,hg⟩
  · rintro ⟨Q,Z,hg⟩
    simpa only [mul_one] using (unique a.2 (pull hg b.2) hd).trans (pull_link hg b.2)

theorem lift_lower (hd : Module.finrank F (solveSpace A.s) = h) :
    LowerLink A A P ↔ P ∈ Third.Wide.parent A.s := by
  constructor
  · rintro ⟨Q,Z,hg⟩
    exact (middle_match_iff _ _ _).mpr ⟨Q,hg.quad_eq⟩
  · intro hp
    obtain ⟨Q,hQ⟩ := (middle_match_iff A.s A.s P).mp hp
    obtain ⟨U,Z,hz⟩ := lift_parent A.s A P Q hQ
    let p : SolvePairs A.s h := ⟨(A.S,A.B),A.ok,A.full⟩
    have ht (V : Planes A.s h) : V.val = ⊤ := by
      let : AddCommGroup (solveSpace A.s) :=
        @Submodule.addCommGroup F (Scalars d e) _ Prod.instAddCommGroup _ (solveSpace A.s)
      apply Submodule.eq_of_le_of_finrank_le (S₁ := V.val) le_top
      rw [finrank_top,hd,V.property]
    have he : solveRange p = solveRange (pair U) :=
      (ht ⟨_,solveRange_finrank p⟩).trans ((ht U).symm.trans (pair_range U).symm)
    obtain ⟨R,hS,hB⟩ := (solveRange_eq_iff p (pair U)).mp he
    have h0 : A.Admits (datum U) (1,1,R) := ⟨fun _ => rfl,hS,hB⟩
    have hx : A.Admits A (P*1,Q*1,Z*R) := h0.trans hz
    simp only [mul_one] at hx
    exact ⟨_,_,hx⟩

theorem stab_parent (h3 : Module.finrank F (solveSpace a.1.s) = h)
    (h4 : Module.finrank F (allowed a.1) ≤ k) : stab a = Third.Wide.parent a.1.s :=
  Subgroup.ext fun _ => (lift_upper h4).trans (lift_lower h3)

end Orb

namespace Pilot5222

open Orb

theorem orbLower (i : Fin 12) (P : First 5) :
    Link (table i) (table i) P ↔ LowerLink (table i).1 (table i).1 P :=
  lift_upper (orbBound i)

theorem orbParent (i : Fin 12) (hi : i.val < 6) : stab (table i) = Third.Wide.parent (table i).1.s := by
  have hh : ∀ j : Fin 12, j.val < 6 → (orbMiddle j).1 = 2 := by decide +kernel
  exact stab_parent ((congrArg Prod.fst (orbMiddle_eq i)).trans (hh i hi)) (orbBound i)

#print axioms orbLower
#print axioms orbParent

end Pilot5222
end Gruppen2048.Binary.Fourth.Layer
