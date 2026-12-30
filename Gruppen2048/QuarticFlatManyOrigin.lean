module

public import Gruppen2048.QuarticFlatManyExtract

/-! Realizing compatible radical marks with an additive coordinate on the quotient. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Many

open Third Third.Pairing

variable {d e : ℕ} {a : Base d e}

theorem rad_flat {e : ℕ} (q : Coeffs e) (w) : rad q (flatPart q w) = 0 := by
  rw [flatPart,LinearMap.sub_apply,LinearMap.id_apply,map_sub,rad_id _ (rad_mem _ _),sub_self]

theorem flat_id {e : ℕ} (q : Coeffs e) (w) : flatPart q (flatPart q w) = flatPart q w := by
  exact (sub_eq_self.mpr (rad_flat q w))

theorem polar_flat {e : ℕ} (q : Coeffs e) (w) : polar q (flatPart q w) = polar q w := by
  rw [flatPart,LinearMap.sub_apply,LinearMap.id_apply,map_sub,rad_mem,sub_zero]

structure Origin (p : Data a) where
  b : Lift a (bit p.q) p.n
  R : a.Q → Vec e
  middle : ∀ w, R (firstFactor a.S w) = flatPart p.q w
  add : ∀ x y, a.c x = 0 → a.c y = 0 → R (x*y) = R x + R y
  fixed : ∀ x, flatPart p.q (R x) = R x

theorem origin_exists (p : Data a) : Nonempty (Origin p) := by
  obtain ⟨b⟩ := lift_exists p.fits
  have hi (i : Fin e) : Nonempty (Readout a ((coordForm i).comp (flatPart p.q)) (fun _ _ => 0)) :=
    a.readout_free _ (fun x hx => by
      rw [LinearMap.comp_apply,flat_zero _ (p.axis x hx),map_zero])
  let u := fun (x : a.Q) i => (hi i).some.u x
  exact ⟨⟨b,fun x => flatPart p.q (u x),fun w => by
    rw [show u (firstFactor a.S w) = flatPart p.q w from funext fun i => (hi i).some.middle w,
      flat_id],fun x y hx hy => by
    rw [show u (x*y) = u x + u y from funext fun i => (hi i).some.add hx hy,map_add],
    fun _ => flat_id _ _⟩⟩

namespace Origin

variable {p : Data a} (o : Origin p)

noncomputable def j (x y : a.Q) := Scalar.form p.q (o.R x) (o.R y) + o.b.coc x y

theorem law : a.Law o.j := by
  have hu : o.R 1 = 0 := (o.middle 0).trans (map_zero _)
  have h : a.Law (fun x y => Scalar.form p.q (o.R x) (o.R y)) := by
    refine ⟨fun x _ => ?_,fun x _ => ?_,fun x y z hx hy hz => ?_⟩
    · dsimp only
      rw [hu,(Scalar.normal _).left]
    · dsimp only
      rw [hu,(Scalar.normal _).right]
    dsimp only
    rw [o.add x y hx hy,o.add y z hy hz,(Scalar.normal _).assoc]
  exact h.add o.b.law

theorem mid (u v) :
    o.j (firstFactor a.S u) (firstFactor a.S v) =
    Scalar.form p.q (flatPart p.q u) (flatPart p.q v) + bit p.q u * bit p.q v := by
  rw [j,o.middle,o.middle,o.b.middle]

theorem mixed (r) (x : a.Q) : a.mix o.j r x = polar p.q r (o.R x) + p.n x.2 r := by
  unfold mix skewBit j
  rw [o.middle,add_add_add_comm,← polar_eq,polar_flat]
  exact congrArg (_ + ·) (o.b.mixed r x)

theorem realizes : Realizes p o.j := by
  refine ⟨o.law,fun w => ?_,fun r hr x _ => ?_⟩
  · rw [middleSquare,o.mid,Single.scalar_square]
    exact flat_diag _ _
  rw [o.mixed,hr,LinearMap.zero_apply,zero_add]

end Origin

theorem realize (p : Data a) : ∃ j, Realizes p j := by
  obtain ⟨o⟩ := origin_exists p
  exact ⟨_,o.realizes⟩

end Gruppen2048.Binary.Fourth.Flat.Base.Many
