module

public import Gruppen2048.LayerCubic

/-! Die Fortsetzbarkeit über jedem bereits gelösten Punkt ist durch
eine einzige lineare Gleichung im gemeinsamen g und allen f charakterisiert. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}
    {g : Pair d → Vec h} {t : Twist A.s → Twist A.s → Third.Carrier r.T}

def vary (r : Next A k) (t : Twist A.s → Twist A.s → Third.Carrier r.T)
    (a : Pair d → Vec h) (c : Twist A.s → Twist A.s → Vec k) (x y : Twist A.s) :=
  t x y + liftG r.T a x.2 y.2 + carrierInc r.T (c x y)

theorem vary_proj (ht : System r g t) (a : Pair d → Vec h)
    (c : Twist A.s → Twist A.s → Vec k) (x y : Twist A.s) :
    carrierProj r.T (vary r t a c x y) = (parent A (g+a)).factor x y := by
  have he : ∀ u, carrierProj r.T (carrierInc r.T u) = 0 := (standardLayers r.T).proj_inc
  rw [vary,map_add,map_add,he,add_zero,ht.proj,liftG_proj,factor_shift]
  rfl

theorem vary_all (ht : System r g t) (a : Pair d → Vec h)
    {t' : Twist A.s → Twist A.s → Third.Carrier r.T} (ht' : System r (g+a) t') :
    ∃ c, vary r t a c = t' := by
  have hex (x y : Twist A.s) : ∃ w, carrierInc r.T w = t' x y - (t x y + liftG r.T a x.2 y.2) := by
    apply (carrier_exact r.T _).mp
    rw [map_sub,map_add,ht'.proj,ht.proj,liftG_proj,factor_shift]
    exact sub_self _
  choose c hc using hex
  refine ⟨c,?_⟩
  funext x y
  rw [vary,hc,add_sub_cancel]

theorem vary_diff (ht : System r g t) (a : Pair d → Vec h)
    (c : Twist A.s → Twist A.s → Vec k) (x y z : Twist A.s) :
    diff (vary r t a c) x y z = carrierInc r.T
      (r.C x.2 ((parent A g).factor y z) + carry r.T a x.2 y.2 z.2 + diff c x y z) := by
  have he := ht.law x y z
  change diff t x y z = carrierInc r.T (0 + r.C x.2 ((parent A g).factor y z)) at he
  rw [zero_add] at he
  rw [map_add,map_add,← he,← liftG_delta]
  simp only [diff,vary,map_add,map_sub,
    show ∀ u v : Twist A.s, (u*v).2 = u.2 + v.2 from fun _ _ => rfl]
  abel

theorem vary_iff (ht : System r g t) (a : Pair d → Vec h)
    (c : Twist A.s → Twist A.s → Vec k) :
    System r (g+a) (vary r t a c) ↔ Inflated A.s (phi r.T r.C a) c := by
  have left (x : Twist A.s) : vary r t a c 1 x = carrierInc r.T (c 1 x) := by
    change t 1 x + liftG r.T a 0 x.2 + carrierInc r.T (c 1 x) = _
    simp [ht.left,liftG,sectionLift,bitLift_zero]
  have right (x : Twist A.s) : vary r t a c x 1 = carrierInc r.T (c x 1) := by
    change t x 1 + liftG r.T a x.2 0 + carrierInc r.T (c x 1) = _
    simp [ht.right,liftG,sectionLift,bitLift_zero]
  have law (x y z : Twist A.s) :
      diff (vary r t a c) x y z = carrierInc r.T
        ((0 : Twist A.s → Twist A.s → Twist A.s → Vec k) x y z +
          r.C (first A.s x) ((parent A (g+a)).factor y z)) ↔
      diff c x y z = phi r.T r.C a x.2 y.2 z.2 := by
    rw [vary_diff ht,factor_shift,(carrierInc_injective r.T).eq_iff,map_add (r.C _)]
    simp only [Pi.zero_apply,zero_add,first,phi,Pi.add_apply,add_assoc,add_right_inj]
    exact ⟨pair_move,fun he => by rw [he,← add_assoc,twice,zero_add]⟩
  constructor
  · intro hs
    refine ⟨⟨fun x => carrierInc_injective r.T ?_,fun x => carrierInc_injective r.T ?_⟩,
      fun x y z => (law x y z).mp (hs.law x y z)⟩
    · rw [← left,hs.left,map_zero]
    · rw [← right,hs.right,map_zero]
  · intro hs
    exact ⟨⟨fun x => by rw [left,hs.left,map_zero],fun x => by rw [right,hs.right,map_zero]⟩,
      vary_proj ht a c,fun x y z => (law x y z).mpr (hs.law x y z)⟩

def Allows (r : Next A k) (a : Pair d → Vec h) (S : Vec e →ₗ[F] Vec k) (B : ActionData d e k) :=
  Boundary (phi r.T r.C a + defect A.s S B)

theorem fits_shift_iff (hg : Fits r g) (a : Pair d → Vec h) :
    Fits r (g+a) ↔ ∃ S B, Allows r a S B := by
  obtain ⟨t,ht⟩ := (fits_iff_system r g).mp hg
  rw [fits_iff_system]
  refine Iff.trans ?_ (inflate_iff A.s (phi_tri r.T r.C a))
  constructor
  · rintro ⟨t',ht'⟩
    obtain ⟨c,rfl⟩ := vary_all ht a ht'
    exact ⟨c,(vary_iff ht a c).mp ht'⟩
  · rintro ⟨c,hc⟩
    exact ⟨_,(vary_iff ht a c).mpr hc⟩

theorem allows_iff (S : Vec e →ₗ[F] Vec k) (B : ActionData d e k) (a : Pair d → Vec h) :
    Allows r a S B ↔ ∀ x y,
      r.T (pol (diag a) x y) + (r.C x (pol (diag a) x y) + r.C y (diag a x)) +
      (S (cross A.s x y + cross A.s y x) +
        (B x (cross A.s x y + cross A.s y x) + B y (quad A.s x))) = 0 := by
  rw [Allows,boundary_iff_obstruction ((phi_tri _ _ _).add (defect_tri _ _ _))]
  simp only [obstruction_add,phi_obs,defect_obstruction]

#print axioms fits_shift_iff
#print axioms allows_iff

end Gruppen2048.Binary.Fourth.Layer
