module

public import Gruppen2048.CubicWideExtensionFormula
public import Gruppen2048.CubicWideWeights

/-! Transporting a minimal base into a larger one. After summing over
solution planes only the transporters of the supporting middle space
remain, even when the target has a different dimension. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d e r h : ℕ}

def Fits (a : Base d r h) (b : Base d e h) : Prop :=
  a.t = b.t ∧ a.E = b.rows

theorem Fits.rows {a : Base d r h} {b : Base d e h} (ha : Fits a b) :
    a.rows = b.rows := by
  unfold Base.rows
  rw [ha.1]

theorem Fits.smul {a : Base d r h} {b : Base d e h} (ha : Fits a b) (g : Changes d h) :
    Fits (g • a) (g • b) := by
  constructor
  · exact LinearMap.ext fun f => by rw [move_apply,move_apply,ha.1]
  · rw [Base.rows_move,← ha.2]
    rfl

theorem Fits.unique {a c : Base d r h} {b : Base d e h} (ha : Fits a b) (hc : Fits c b) :
    a = c := Base.ext (ha.1.trans hc.1.symm) (ha.2.trans hc.2.symm)

abbrev Transport (a : Base d r h) (b : Base d e h) :=
  {g : Changes d h // Fits (g • a) b}

abbrev ToRows (s : Family d r) (E : Submodule F (Coeffs d)) :=
  {P : First d // movedSpace P (middleSpace s) = E}

theorem transport_card (A : Datum d r h) (b : Base d e h)
    (hb : Module.finrank F b.rows = r) :
    Nat.card (Transport (forget A) b) = Nat.card (Arrows A (rootOf ⟨b,hb⟩).val.rep) := by
  let c : Root d r h := rootOf ⟨b,hb⟩
  have he (g : Changes d h) :
      Fits (g • forget A) b ↔ g • forget A = forget c.val.rep := by
    rw [Base.forget_rep]
    exact ⟨fun h => Base.ext h.1 h.2,fun h => ⟨congrArg Base.t h,congrArg Base.E h⟩⟩
  let f : Arrows A c.val.rep → Transport (forget A) b := fun u =>
    ⟨(u.val.1,u.val.2.2),(he _).mpr ((move_iff _ _ _).mpr ⟨u.val.2.1,u.property⟩)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨P,Q,Z⟩,hp⟩ ⟨⟨P',Q',Z'⟩,hq⟩ h
      have hh : (P,Z) = (P',Z') := congrArg Subtype.val h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      have : Q = Q' := unique hp hq
      subst Q'
      rfl
    · rintro ⟨g,hg⟩
      obtain ⟨Q,hQ⟩ := (move_iff _ _ _).mp ((he g).mp hg)
      exact ⟨⟨(g.1,Q,g.2),hQ⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

theorem transport_sum (s : Family d r) (b : Base d e h) [Fintype (Planes s h)] :
    (∑ U : Planes s h, Nat.card (Transport (forget (datum U)) b)) = Nat.card (ToRows s b.rows) := by
  by_cases hb : Module.finrank F b.rows = r
  · let c : Root d r h := rootOf ⟨b,hb⟩
    have hc : middleSpace c.val.rep.s = b.rows := congrArg Base.E (Base.forget_rep _)
    simp only [fun A : Datum d r h => transport_card A b hb]
    rw [← parent_card]
    change Nat.card (ToRows s (middleSpace c.val.rep.s)) = _
    rw [hc]
  · have hn : IsEmpty (ToRows s b.rows) := ⟨fun P => hb
      ((congrArg (fun E : Submodule F (Coeffs d) => Module.finrank F E) P.property.symm).trans
        ((movedSpace_dim _ _).trans (middle_finrank _)))⟩
    rw [Nat.card_of_isEmpty]
    refine Finset.sum_eq_zero fun U _ => ?_
    have : IsEmpty (Transport (forget (datum U)) b) := ⟨fun g =>
      hn.false ⟨g.val.1,g.property.2⟩⟩
    exact Nat.card_of_isEmpty

#print axioms transport_sum

end Gruppen2048.Binary.Third.Wide
