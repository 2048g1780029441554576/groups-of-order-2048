module

public import Gruppen2048.LayerChartShift

/-! Die Scherungen am Ursprung werden am selben Sektionswechsel abgelesen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

namespace Seed

theorem origin (s : Seed r) {b : Change r} {f : Gauge r} {q : Pair d → Vec k}
    {a : Vec d →ₗ[F] Vec e} {c : Vec e →ₗ[F] Vec h}
    (hj : b.j = midMove A.s a) (hz : b.Z = 1) (hu : b.U = MulEquiv.refl _)
    (hf : ∀ w, carrierProj r.T (f (firstFactor A.s w)) = c w)
    (he : b.Rel (bump r s.t q) s.t f) :
    s.start.Offset 0 a c q := by
  obtain ⟨l,p,hp⟩ := s.locate 0 (Increment.nil r)
  have hh := he.gauge l l
  have hb := s.locate_bump hp q
  rw [add_zero] at hb hp
  rw [hb,hp] at hh
  let D := parent A (s.start.g+(0 : Lower r).val.1)
  let w := fun x => carrierProj r.T (f x + l (b.j x) - b.L (l x))
  obtain ⟨i,hi,hw⟩ := D.realize_linear D b.j b.Z w
    (hh.factor (s.start.lifted_law 0 (p+q)) (s.start.lifted_law 0 p))
  have hm : Marked A (s.start.g+(0 : Lower r).val.1) i a c := by
    refine ⟨w,⟨by rwa [← hj],by rw [hz] at hw; exact hw⟩,fun v => ?_⟩
    simp only [w,map_sub,map_add,b.proj,hj,hz,midMove_fst,hf]
    exact add_sub_cancel_right _ _
  refine ⟨i,hm,?_⟩
  have h := hh.packed (s.start.lifted_law 0 (p+q)) (s.start.lifted_law 0 p) hi hw
  rw [hu,← s.start.lifted_pack,← s.start.lifted_pack] at h
  change Exact (fun u v => s.start.cocycle (0,p+q) u v - s.start.cocycle (0,p) (i u) (i v)) at h
  convert h using 1
  funext u v
  have h1 : s.start.cocycle (0,p) (i u) (i v) =
      s.start.cocycle (0,0) (i u) (i v) + bil p (i u).val.1 (i v).val.1 :=
    s.start.top_add (0,0) p _ _
  have h2 : s.start.cocycle (0,p+q) u v =
      s.start.cocycle (0,0) u v + bil (p+q) u.val.1 v.val.1 :=
    s.start.top_add (0,0) (p+q) _ _
  rw [h1,h2,hm.first,hm.first,sub_eq_add_neg _ (bil q _ _),
    neg_eq_of_add_eq_zero_left (twice (bil q _ _))]
  simp only [bil,Pi.add_apply,smul_add,Finset.sum_add_distrib]
  abel

#print axioms origin

end Seed
end Gruppen2048.Binary.Fourth.Layer
