module

public import Gruppen2048.QuarticFlatIncPlane

/-! Moving vectors determine their plane and the number of its fixed vectors. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] [Finite V]
    {D : V →ₗ[F] V} {x y : V}

open scoped Classical

abbrev square (D : V →ₗ[F] V) := D.comp D

abbrev cycle (D : V →ₗ[F] V) := square D - (LinearMap.id + D)

omit [Finite V] in
theorem cycle_iff : x ∈ LinearMap.ker (cycle D) ↔ D (D x) = x + D x := by
  rw [LinearMap.mem_ker,cycle,LinearMap.sub_apply,sub_eq_zero]; rfl

theorem degree_two {J : Plane D} (h : x ∈ J.val) (hd : D x ≠ 0) (hh : D (D x) = 0)
    (r : Regular D) : degree J = 2 := by
  have hx : x ≠ 0 := by rintro rfl; exact hd (map_zero _)
  have hy := J.property.2 x h
  let L := J.val ⊓ LinearMap.ker D
  have he : Nat.card {z : V // z ∈ L ∧ z ≠ 0} = 1 := by
    apply card_only _ (D x)
    intro z
    constructor
    · rintro ⟨⟨hz,hk⟩,hne⟩
      change D z = 0 at hk
      rcases pair_mem hx h hy hd (fun e => hx (r x e)) hz with e|e|e|e
      · exact (hne e).elim
      · exact (hd (e ▸ hk)).elim
      · exact e
      rw [e,map_add,hh,add_zero] at hk
      exact (hd hk).elim
    rintro rfl
    exact ⟨⟨hy,hh⟩,hd⟩
  have hw := without_zero L
  rw [he] at hw
  exact hw.symm

theorem degree_one {J : Plane D} (h : x ∈ J.val) (hd : D x ≠ 0)
    (hh : D (D x) = x + D x) (r : Regular D) : degree J = 1 := by
  have hx : x ≠ 0 := by rintro rfl; exact hd (map_zero _)
  have hy := J.property.2 x h
  apply card_only (fun z : V => z ∈ J.val ⊓ LinearMap.ker D) 0
  intro z
  constructor
  · rintro ⟨hz,hk⟩
    change D z = 0 at hk
    rcases pair_mem hx h hy hd (fun e => hx (r x e)) hz with e|e|e|e
    · exact e
    · exact (hd (e ▸ hk)).elim
    · have h' := hh.symm.trans (show D (D x) = 0 by rw [← e,hk])
      exact (hx (r x (add_left_cancel (h'.trans (lineMap_double x).symm)))).elim
    rw [e,map_add,hh,add_comm x,← add_assoc,lineMap_double,zero_add] at hk
    exact (hx hk).elim
  rintro rfl
  exact zero_mem _

noncomputable def throughSum (D : V →ₗ[F] V) (w : ℕ → ℕ) (x : V) :=
  tally fun J : Through D x => w (degree J.val)

theorem through_one (r : Regular D) (w : ℕ → ℕ) (hd : D x ≠ 0)
    (h : D (D x) ∈ Submodule.span F ({x,D x} : Set V)) (k : ℕ)
    (hk : ∀ J : Through D x, degree J.val = k) : throughSum D w x = w k := by
  have hx : x ≠ 0 := by rintro rfl; exact hd (map_zero _)
  have he : D x ≠ x := fun e => hx (r x e)
  let a : Through D x := ⟨makePlane hx hd he (planeBasis_mem_right _ _) h,planeBasis_mem_left _ _⟩
  have hc : Nat.card (Through D x) = 1 := by
    have hu (b : Through D x) : a = b :=
      Subtype.ext (Subtype.ext (pair_eq hx b.property (b.val.property.2 x b.property) hd he))
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun b c => (hu b).symm.trans (hu c)⟩,⟨a⟩⟩
  unfold throughSum
  rw [tally_congr (g := fun _ => w k) (fun J => congrArg w (hk J)),tally_const,hc,one_mul]

theorem through_move (r : Regular D) (w : ℕ → ℕ) (hd : D x ≠ 0) :
    throughSum D w x = (if D (D x) = 0 then w 2 else 0) +
      (if D (D x) = x + D x then w 1 else 0) := by
  have hx : x ≠ 0 := by rintro rfl; exact hd (map_zero _)
  have he : D x ≠ x := fun e => hx (r x e)
  by_cases hj : D (D x) = 0
  · have hn : D (D x) ≠ x + D x := fun e =>
      he (add_left_cancel (e.symm.trans (hj.trans (lineMap_double x).symm)))
    rw [ite_eq_left hj,ite_eq_right hn,add_zero]
    exact through_one r w hd (hj.symm ▸ zero_mem _) 2 fun J => degree_two J.property hd hj r
  rw [ite_eq_right hj,zero_add]
  by_cases hc : D (D x) = x + D x
  · rw [ite_eq_left hc]
    exact through_one r w hd (by rw [hc]; exact Submodule.add_mem _ (planeBasis_mem_left x (D x)) (planeBasis_mem_right _ _)) 1 fun J => degree_one J.property hd hc r
  rw [ite_eq_right hc]
  have no (J : Through D x) : False := by
    have hy := J.val.property.2 x J.property
    rcases pair_mem hx J.property hy hd he (J.val.property.2 _ hy) with e|e|e|e
    · exact hj e
    · apply he
      have hh := r (x + D x) (by rw [map_add,e,add_comm])
      exact add_left_cancel (hh.trans (lineMap_double x).symm)
    · exact hd (r _ e)
    exact hc e
  unfold throughSum
  rw [tally_congr (g := fun _ => 0) (fun J => (no J).elim),tally_const,mul_zero]

end Gruppen2048.Binary.Fourth.Flat.Incidence
