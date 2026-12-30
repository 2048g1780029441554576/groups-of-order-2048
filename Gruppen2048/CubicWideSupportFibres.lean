module

public import Gruppen2048.CubicWideSupportTerm

/-! The fibre at a fixed middle space consists of the affine fixed
points of its expanded datum. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d e r h : ℕ} {g : Changes d h}

namespace FixedRoot

variable (a : FixedRoot g r)

def overOf (x : FixedSheets a.val.val e g) : FixedOver a e :=
  ⟨⟨x.val.1.E,x.property.1.2.le.trans x.val.1.rows_le,x.val.1.dim⟩,by
    have hh := congrArg Sigma.fst x.property.2
    rw [smul_base] at hh
    exact congrArg Base.E hh⟩

noncomputable abbrev Points (E : FixedOver a e) :=
  MulAction.fixedBy (expandFixed a E).val.rep.space (lift (expandFixed a E))

def attach (E : FixedOver a e) (u : a.Points E) :
    {x : FixedSheets a.val.val e g // a.overOf x = E} :=
  ⟨⟨⟨expand a.val E.val,u.val⟩,⟨rfl,(expand_rows a.val E.val).symm⟩,
    (fixed_iff (expandFixed a E) _).mpr u.property⟩,rfl⟩

theorem attach_bijective (E : FixedOver a e) : Function.Bijective (a.attach E) := by
  constructor
  · intro x y he
    have hh := congrArg (fun u : {x : FixedSheets a.val.val e g // a.overOf x = E} =>
      u.val.val) he
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj hh).2)
  · rintro ⟨⟨⟨b,v⟩,hb,hv⟩,he⟩
    have heq : b = (expandFixed a E).val := Base.ext hb.1.symm
      (congrArg (fun W : FixedOver a e => W.val.val) he)
    subst b
    exact ⟨⟨v,(fixed_iff _ _).mp hv⟩,rfl⟩

theorem sheets_eq (e : ℕ) : Nat.card (FixedSheets a.val.val e g) = extensions a e := by
  classical
  let : Fintype (FixedOver a e) := Fintype.ofFinite _
  rw [card_total_fibers a.overOf,extensions,finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [← Nat.card_congr (Equiv.ofBijective _ (a.attach_bijective E))]
  exact Datum.fixed_pow _ _

end FixedRoot

def rootAt (A : Datum d r h) (g : A.stabilizer) (ha : (forget A).rows = (forget A).E) :
    FixedRoot (exterior A g) r := ⟨⟨forget A,ha⟩,exterior_stable A g⟩

theorem extTerm_eq (A : Datum d r h) (g : A.stabilizer) (ha : (forget A).rows = (forget A).E)
    (e : ℕ) : extTerm A e g = extensions (rootAt A g ha) e :=
  (rootAt A g ha).sheets_eq e

#print axioms extTerm_eq

end Gruppen2048.Binary.Third.Wide
