module

public import Gruppen2048.LayerChangePack

/-! Die veränderlichen Anteile der Faktoren sind additiv. Ihre Zuordnung
zu den unteren Koordinaten benötigt keine Wahl einer oberen Spalte. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

structure Increment (r : Next A k) (x : X d e h k) (v : Sheet r) : Prop where
  norm : Normal v
  law : defectLaw r v
  proj : ∀ a b, carrierProj r.T (v a b) = bil x.1 a.2 b.2
  sq : ∀ w, v (firstFactor A.s w) (firstFactor A.s w) = carrierInc r.T (x.2.1 w)
  skew : ∀ a w, v a (firstFactor A.s w) - v (firstFactor A.s w) a =
    carrierInc r.T (x.2.2 a.2 w)

namespace Increment

variable {x y : X d e h k} {v u : Sheet r}

theorem nil (r : Next A k) : Increment r 0 0 := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,?_,?_,?_,?_⟩
  · intro a b c; simp [diff]
  · intro a b; simp [bil]
  · intro w; simp
  · intro a w; simp

theorem plus (hv : Increment r x v) (hu : Increment r y u) :
    Increment r (x+y) (v+u) := by
  refine ⟨⟨fun a => by simp [hv.norm.left,hu.norm.left],
    fun a => by simp [hv.norm.right,hu.norm.right]⟩,?_,?_,?_,?_⟩
  · intro a b c
    simp only [Pi.add_apply,map_add,← hv.law a b c,← hu.law a b c,diff]
    abel
  · intro a b
    simp only [Pi.add_apply,map_add,hv.proj,hu.proj,Prod.fst_add,bil,smul_add,
      Finset.sum_add_distrib]
  · intro w
    simp only [Pi.add_apply,hv.sq,hu.sq,Prod.snd_add,Prod.fst_add,LinearMap.add_apply,map_add]
  · intro a w
    simp only [Pi.add_apply,Prod.snd_add,LinearMap.add_apply,map_add,← hv.skew,← hu.skew]
    abel

theorem shifted (o : Start r) (hv : Increment r x v) :
    System r (o.g+x.1) (o.t+v) := by
  refine ⟨⟨fun a => by simp [o.law.left,hv.norm.left],
    fun a => by simp [o.law.right,hv.norm.right]⟩,?_,?_⟩
  · intro a b
    rw [Pi.add_apply,Pi.add_apply,map_add,o.law.proj,hv.proj,factor_shift]
    rfl
  · intro a b c
    have hh := hv.law a b c
    rw [hv.proj] at hh
    have he := system_law o.law a b c
    rw [o.law.proj] at he
    change diff _ _ _ _ = carrierInc r.T (0 + r.C a.2 ((parent A (o.g+x.1)).factor b c))
    rw [factor_shift,zero_add,map_add,map_add,← he]
    change _ = _ + carrierInc r.T (r.C a.2 (bil x.1 b.2 c.2))
    rw [← hh]
    simp only [diff,Pi.add_apply]
    abel

theorem coordinates (o : Start r) (x : Lower r) (hv : Increment r x.val v) :
    ∃ (l : Gauge r) (p : Pair d → Vec k),
      (∀ a, carrierProj r.T (l a) = 0) ∧ Seed.rewrite r (o.t+v) l = o.lifted x p := by
  obtain ⟨c,hc⟩ := vary_all o.law x.val.1 (hv.shifted o)
  have he (a b) : v a b = liftG r.T x.val.1 a.2 b.2 + carrierInc r.T (c a b) := by
    have h := congrFun (congrFun hc a) b
    simp only [vary,Pi.add_apply,add_assoc] at h
    exact (add_left_cancel h).symm
  have hi : Inflated A.s (phi r.T r.C x.val.1) c :=
    (vary_iff o.law _ _).mp (hc.symm ▸ hv.shifted o)
  have hm : MidInput A.s (phi r.T r.C x.val.1) x.val.2.1 x.val.2.2 c := by
    refine ⟨hi.toNormal,hi.law,?_,?_⟩
    · intro w
      apply carrierInc_injective r.T
      have hh := (he (firstFactor A.s w) (firstFactor A.s w)).symm.trans (hv.sq w)
      have hz : (firstFactor A.s w).2 = 0 := rfl
      simp [hz,liftG,sectionLift,bitLift_zero] at hh
      exact hh
    · intro a w
      apply carrierInc_injective r.T
      have hh := hv.skew a w
      rw [he,he] at hh
      have hz : (firstFactor A.s w).2 = 0 := rfl
      simp [hz,liftG,sectionLift,bitLift_zero,← map_sub] at hh
      exact hh
  obtain ⟨p,b,hb⟩ := mid_unique (phi_tri _ _ _) hm (Start.bottom_input x)
  refine ⟨fun u => carrierInc r.T (b u),p,fun _ => (standardLayers r.T).proj_inc _,?_⟩
  funext a z
  have hh := congrArg (carrierInc r.T) (hb a z)
  simp only [adjust,topAdd,map_sub,map_add,map_zero] at hh
  have hz : ∀ w, carrierProj r.T (carrierInc r.T w) = 0 := (standardLayers r.T).proj_inc
  simp only [Seed.rewrite,hz,map_zero,sub_zero,Pi.add_apply,he,Start.lifted,Start.cap,vary]
  rw [← sub_eq_zero]
  exact Eq.trans (by abel) hh

#print axioms coordinates

end Increment
end Gruppen2048.Binary.Fourth.Layer
