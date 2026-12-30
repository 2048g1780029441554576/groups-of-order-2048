module

public import Gruppen2048.QuarticFlatIncBuild

/-! The packet parametrization is bijective, including the free rows. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {d : ℕ} {P : BasisChange d}

theorem realize_inj : Function.Injective (realize (P := P)) := by
  rintro ⟨c,n,J,a⟩ ⟨c',n',J',a'⟩ h
  have hc : c.val = c'.val := by
    have hh := congrArg (fun u : Packet.Fixed P => u.val.C) h
    cases a <;> cases a' <;> exact hh
  have hn : n.val = n'.val := by
    have hh := congrArg (fun u : Packet.Fixed P => u.val.n) h
    cases a <;> cases a' <;> exact hh
  have hJ : J.val = J'.val := by
    have hh := congrArg (fun u : Packet.Fixed P => u.val.J) h
    cases a <;> cases a' <;> exact hh
  obtain rfl : c = c' := Subtype.ext hc
  obtain rfl : n = n' := Subtype.ext hn
  obtain rfl : J = J' := Subtype.ext hJ
  rw [show a = a' from decorate_inj c n J h]

def planeOf (u : Packet.Fixed P) : Plane (drift P) :=
  ⟨u.val.J,u.val.dim,fun x hx => u.val.J.sub_mem (u.property.2.1 x hx) hx⟩

theorem realize_surj : Function.Surjective (realize (P := P)) := by
  intro u
  let c : Character P := ⟨u.val.C,u.val.nz,u.property.1⟩
  let n : Mark P c.val := ⟨u.val.n,u.property.2.2.2.1⟩
  let J := planeOf u
  have hp := shift_zero.mpr u.property.2.2.2.2
  have hi := u.val.inside
  rcases scalar_cases u.val.s with h|h
  · rw [h,zero_smul,sub_zero] at hi
    have hq : Blank c.val n.val ∨ u.val.q ∈ products c.val := by
      by_cases hn : Blank c.val n.val
      · exact Or.inl hn
      exact Or.inr (u.val.low h (nonblank hn)).1
    let a : Lower c.val n.val J := (⟨_,hi,hp⟩,⟨_,u.property.2.2.1,u.val.outside,hq⟩)
    exact ⟨⟨c,n,J,Sum.inr a⟩,Subtype.ext (Packet.ext _ rfl rfl rfl rfl h.symm rfl)⟩
  rw [h,one_smul] at hi
  have hq : u.val.q ∈ lines c.val n.val := (u.val.high h).1
  have hz : u.val.p ∈ lines c.val n.val := by
    have he := (lines c.val n.val).add_mem (Submodule.mem_sup_left (floor_le c.val J hi)) hq
    rwa [sub_add_cancel] at he
  have hn : u.val.p ∉ floorSpace c.val J := by
    intro he
    have hm := (floorSpace c.val J).sub_mem he hi
    rw [sub_sub_cancel] at hm
    exact u.val.outside hm
  let a : Upper c.val n.val J := (⟨_,hz,hp,hn⟩,⟨_,hi⟩)
  exact ⟨⟨c,n,J,Sum.inl a⟩,Subtype.ext
    (Packet.ext _ rfl rfl (sub_sub_cancel u.val.p u.val.q) rfl h.symm rfl)⟩

theorem tally_sum {A B : Type} [Finite A] [Finite B] (f : A ⊕ B → ℕ) :
    tally f = tally (fun a => f (Sum.inl a)) + tally (fun b => f (Sum.inr b)) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  unfold tally
  rw [Subsingleton.elim (Fintype.ofFinite (A ⊕ B)) (inferInstance : Fintype (A ⊕ B)),
    Fintype.sum_sum_type]

theorem tally_prod {A B : Type} [Finite A] [Finite B] (f : A × B → ℕ) :
    tally f = tally (fun a => tally (fun b => f (a,b))) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  unfold tally
  rw [Subsingleton.elim (Fintype.ofFinite (A × B)) (inferInstance : Fintype (A × B)),
    Fintype.sum_prod_type]

noncomputable def upperSum (c : Character P) (n : Mark P c.val) (J : Plane (drift P)) :=
  tally fun a => (upperPacket c n J a).val.weight P

noncomputable def lowerSum (c : Character P) (n : Mark P c.val) (J : Plane (drift P)) :=
  tally fun a => (lowerPacket c n J a).val.weight P

theorem total_sum (P : BasisChange d) :
    Packet.total P = tally fun c : Character P => tally fun n : Mark P c.val =>
      tally fun J : Plane (drift P) => upperSum c n J + lowerSum c n J := by
  let e : Data P ≃ Packet.Fixed P := Equiv.ofBijective _ ⟨realize_inj,realize_surj⟩
  let finiteChoice (C n : Covec d) (J : Plane (drift P)) : Finite (Choice C n J) := by
    let := Fintype.ofFinite (Upper C n J)
    let := Fintype.ofFinite (Lower C n J)
    exact Fintype.finite (inferInstance : Fintype (Upper C n J ⊕ Lower C n J))
  change tally (fun u : Packet.Fixed P => u.val.weight P) = _
  rw [← tally_equiv e (fun a => (realize a).val.weight P) _ (fun _ => rfl),tally_sigma]
  apply tally_congr
  intro c
  rw [tally_sigma]
  apply tally_congr
  intro n
  rw [tally_sigma]
  apply tally_congr
  intro J
  rw [tally_sum]
  rfl

end Gruppen2048.Binary.Fourth.Flat.Incidence
