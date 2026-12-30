module

public import Gruppen2048.QuarticFlatAbove

/-! Quotient first by transformations acting trivially on the top space. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Code

open Third

variable {d e : ℕ} {x y z : Code d e} {g h : BasisChange d}

instance finiteBase : Finite (Base d e) := by
  let f : Base d e → Family d e × (Vec d → F) := fun x => (x.S,x.C)
  apply Finite.of_injective f
  rintro ⟨s,c,_⟩ ⟨s',c',_⟩ h
  have he : c = c' := DFunLike.coe_injective (congrArg Prod.snd h)
  have he' : s = s' := congrArg Prod.fst h
  subst s'; subst c'; rfl

instance finite : Finite (Code d e) := by
  let f : Code d e → Σ a : Base d e, a.Q → a.Q → F := fun x => ⟨x.a,x.j⟩
  apply Finite.of_injective f
  rintro ⟨a,j,_,_⟩ ⟨b,k,_,_⟩ h
  change Sigma.mk (β := fun c : Base d e => c.Q → c.Q → F) a j = ⟨b,k⟩ at h
  cases h; rfl

def marked (d e : ℕ) : Setoid (Code d e) where
  r x y := x.Over y 1
  iseqv := {
    refl := Over.refl
    symm := fun h => by simpa only [inv_one] using h.symm
    trans := fun h k => by simpa only [one_mul] using h.trans k }

abbrev Sheets (d e : ℕ) := Quotient (marked d e)

def sheet (x : Code d e) : Sheets d e := Quotient.mk _ x

theorem sheet_eq : sheet x = sheet y ↔ x.Over y 1 := Quotient.eq

theorem Over.unique (hx : x.Over y g) (hy : x.Over z g) : sheet y = sheet z :=
  sheet_eq.mpr (by simpa only [mul_inv_cancel] using hx.symm.trans hy)

noncomputable def move (g : BasisChange d) : Sheets d e → Sheets d e :=
  Quotient.lift (fun x => sheet (x.transport g).choose) fun x y h =>
    (x.transport g).choose_spec.unique (by
      have hh : x.Over y 1 := h
      simpa only [mul_one] using hh.trans (y.transport g).choose_spec)

theorem move_iff : move g (sheet x) = sheet y ↔ x.Over y g := by
  constructor
  · intro h
    have hh : (x.transport g).choose.Over y 1 := sheet_eq.mp h
    simpa only [one_mul] using (x.transport g).choose_spec.trans hh
  · intro h
    exact (x.transport g).choose_spec.unique h

noncomputable instance action (d e : ℕ) : MulAction (BasisChange d) (Sheets d e) where
  smul := move
  one_smul u := by
    refine Quotient.inductionOn u ?_
    intro x
    exact move_iff.mpr (Over.refl x)
  mul_smul g h u := by
    refine Quotient.inductionOn u ?_
    intro x
    obtain ⟨y,hy⟩ := x.transport h
    obtain ⟨z,hz⟩ := y.transport g
    change move (g*h) (sheet x) = move g (move h (sheet x))
    rw [move_iff.mpr hy,move_iff.mpr hz]
    exact move_iff.mpr (hy.trans hz)

abbrev Orbits (d e : ℕ) := Quotient (MulAction.orbitRel (BasisChange d) (Sheets d e))

theorem orbit_iff :
    MulAction.orbitRel (BasisChange d) (Sheets d e) (sheet x) (sheet y) ↔ Same x y := by
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  have h : Same x y ↔ Same y x := ⟨(rel d e).symm,(rel d e).symm⟩
  rw [h,same_iff]
  exact exists_congr fun _ => move_iff

theorem card_orbits (d e) : Nat.card (Classes d e) = Nat.card (Orbits d e) := by
  let f : Classes d e → Orbits d e := Quotient.map sheet fun _ _ h => orbit_iff.mpr h
  have hi : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro u v h
    exact Quotient.sound (orbit_iff.mp (Quotient.exact h))
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨z,rfl⟩ := Quotient.exists_rep y
    obtain ⟨x,rfl⟩ := Quotient.exists_rep z
    exact ⟨Quotient.mk _ x,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

end Gruppen2048.Binary.Fourth.Flat.Code
