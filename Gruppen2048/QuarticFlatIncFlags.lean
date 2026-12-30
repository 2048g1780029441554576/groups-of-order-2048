module

public import Gruppen2048.QuarticFlatIncJoint

/-! Interpret all flag counts on an arbitrary coordinate space. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {d m : ℕ} {A : V ≃ₗ[F] Vec d} {B : W ≃ₗ[F] Vec m}
    {Z : V →ₗ[F] W} {D : V →ₗ[F] V} {T : W →ₗ[F] W}
    {Y : Submodule F W} {xs ys zs ds ts : List ℕ}

variable [Finite V]

structure Correct (A : V ≃ₗ[F] Vec d) (D : V →ₗ[F] V) (b : Flags) : Prop where
  regular : Regular D
  dim : b.d = d
  first : Cols A A D b.D
  second : Cols A A (square D) b.J
  third : Cols A A (cycle D) b.E
  fixed : b.f = nulls D
  planes : b.planes = Nat.card (Plane D)
  weight : b.weight = tally (degree (D := D))

omit [Finite V] in
theorem regular_delta (g : V ≃ₗ[F] V) : Regular (g.toLinearMap - LinearMap.id) := by
  intro v hv
  change g v - v = v at hv
  exact g.injective (by rw [map_zero,← sub_add_cancel (g v) v,hv,lineMap_double])

omit [Finite V] in
theorem cycle_delta (g : V →ₗ[F] V) :
    g.comp (g-LinearMap.id) - LinearMap.id = cycle (g-LinearMap.id) := by
  let L := g - LinearMap.id
  change g.comp L - LinearMap.id = L.comp L - (LinearMap.id + L)
  ext v
  change g (L v) - v = (g (L v) - L v) - (v + L v)
  rw [add_comm v,sub_add_eq_sub_sub,sub_sub _ (L v) (L v),lineMap_double,sub_zero]

theorem Cols.kernel (h : Cols A A D ds) : 2 ^ (d - boundedRank d ds) = nulls D := by
  rw [nulls_eq,dim_codec A,h.span.rank]

theorem flags_correct {g : V ≃ₗ[F] V} (h : Cols A A g.toLinearMap xs) :
    Correct A (g.toLinearMap - LinearMap.id) (flags d xs) := by
  have r := regular_delta g
  have hd := h.delta
  have hj := hd.comp hd
  have he := (h.comp hd).delta
  rw [cycle_delta] at he
  refine ⟨r,rfl,hd,hj,he,hd.kernel,?_,?_⟩
  · rw [planes_eq r]
    dsimp only [flags]
    rw [hd.kernel,hj.kernel,he.kernel]
    rfl
  rw [weight_eq r]
  dsimp only [flags]
  rw [hd.kernel,hj.kernel,he.kernel]
  rfl

theorem Correct.meet [Finite W] {b : Flags} (h : Correct A D b)
    (hy : Span B Y ys) (hz : Cols A B Z zs) :
    b.meet m ys zs = hits D (Y.comap Z) := by
  have hroot := count_eq hy (hz.comp h.first) h.second
  rw [Submodule.comap_comp,root_meet] at hroot
  have hp : 0 < nulls D := Nat.card_pos
  dsimp only [Flags.meet]
  rw [h.dim,count_eq hy hz h.first,count_eq hy hz h.second,count_eq hy hz h.third,
    hroot,h.fixed,Nat.mul_div_cancel _ hp,h.weight,plane_meet h.regular]

end Gruppen2048.Binary.Fourth.Flat.Incidence
