module

public import Gruppen2048.LayerLinear

/-! Ein voraussetzungsloser Ursprung. Die hier gewählte Sektion darf
einen Fehler haben. Der Fehler sitzt im obersten Kern und liefert die
rechte Seite des linearen Systems. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

theorem Chart.factor_assoc {G H : Type} [Group G] [Group H] {h : ℕ} (D : Chart G H h)
    (x y z : H) : diff D.factor x y z = 0 := by
  have he := congrArg D.z (mul_assoc (D.s x) (D.s y) (D.s z))
  simp only [D.z_mul,D.norm,zero_add,add_zero,map_mul,D.sec] at he
  rw [diff,sub_eq_zero,sub_eq_iff_eq_add,he,add_comm (D.factor y z)]

variable {d e h k : ℕ} {A : Datum d e h} (r : Next A k)

noncomputable def initial (x y : Twist A.s) :=
  carrierPair r.T ((parent A 0).factor x y) 0

noncomputable def offset (x y z : Twist A.s) :=
  carrierFibre (diff (initial r) x y z) + r.C x.2 ((parent A 0).factor y z)

theorem initial_diff (x y z : Twist A.s) :
    diff (initial r) x y z = carrierInc r.T (carrierFibre (diff (initial r) x y z)) := by
  have hz : carrierProj r.T (diff (initial r) x y z) = 0 := by
    rw [diff,map_sub,map_sub,map_add]
    exact (parent A 0).factor_assoc x y z
  obtain ⟨w,hw⟩ := (carrier_exact r.T _).mp hz
  rw [← hw]
  rfl

noncomputable def sectionAt (a : Pair d → Vec h) (x y : Twist A.s) :=
  initial r x y + liftG r.T a x.2 y.2

theorem section_proj (a : Pair d → Vec h) (x y : Twist A.s) :
    carrierProj r.T (sectionAt r a x y) = (parent A a).factor x y := by
  have he := factor_shift (0 : Pair d → Vec h) A a x y
  rw [zero_add] at he
  rw [sectionAt,map_add,liftG_proj,he]
  rfl

theorem section_normal (a : Pair d → Vec h) : Normal (sectionAt r a) := by
  have h0 : (1 : Twist A.s).2 = 0 := rfl
  have hz : carrierPair r.T 0 0 = 0 := rfl
  exact ⟨fun x => by simp [sectionAt,initial,(parent A 0).norm_factor.left,h0,hz,
      liftG,sectionLift,bitLift_zero],
    fun x => by simp [sectionAt,initial,(parent A 0).norm_factor.right,h0,hz,
      liftG,sectionLift,bitLift_zero]⟩

theorem section_diff (a : Pair d → Vec h) (x y z : Twist A.s) :
    diff (sectionAt r a) x y z = carrierInc r.T
      (carrierFibre (diff (initial r) x y z) + carry r.T a x.2 y.2 z.2) := by
  rw [map_add,← initial_diff,← liftG_delta]
  simp only [sectionAt,diff,show ∀ x y : Twist A.s, (x*y).2 = x.2+y.2 from fun _ _ => rfl]
  abel

def Solves (a : Pair d → Vec h) (c : Twist A.s → Twist A.s → Vec k) :=
  Normal c ∧ ∀ x y z, diff c x y z = offset r x y z + phi r.T r.C a x.2 y.2 z.2

theorem initial_law (a : Pair d → Vec h) (c : Twist A.s → Twist A.s → Vec k) :
    System r a (vary r (initial r) a c) ↔ Solves r a c := by
  have hn := section_normal r a
  have norm (x y : Twist A.s) : vary r (initial r) a c x y =
      sectionAt r a x y + carrierInc r.T (c x y) := rfl
  have law (x y z : Twist A.s) :
      diff (vary r (initial r) a c) x y z =
        carrierInc r.T (0 + r.C (first A.s x) ((parent A a).factor y z)) ↔
      diff c x y z = offset r x y z + phi r.T r.C a x.2 y.2 z.2 := by
    have he : diff (vary r (initial r) a c) x y z =
        diff (sectionAt r a) x y z + carrierInc r.T (diff c x y z) := by
      simp only [diff,norm,map_sub,map_add]
      abel
    have hf := factor_shift (0 : Pair d → Vec h) A a y z
    rw [zero_add] at hf
    rw [he,section_diff,← map_add,(carrierInc_injective r.T).eq_iff,hf,
      zero_add,first,first,first,map_add (r.C x.2),← eq_sub_iff_add_eq',
      sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _)]
    simp only [offset,phi,Pi.add_apply]
    abel
  constructor
  · intro hs
    refine ⟨⟨fun x => carrierInc_injective r.T ?_,fun x => carrierInc_injective r.T ?_⟩,
      fun x y z => (law x y z).mp (hs.law x y z)⟩
    · simpa only [norm,hn.left,zero_add,map_zero] using hs.left x
    · simpa only [norm,hn.right,zero_add,map_zero] using hs.right x
  · rintro ⟨hc,he⟩
    refine ⟨⟨fun x => by rw [norm,hn.left,hc.left,map_zero,add_zero],
      fun x => by rw [norm,hn.right,hc.right,map_zero,add_zero]⟩,?_,
      fun x y z => (law x y z).mpr (he x y z)⟩
    intro x y
    rw [norm,map_add,section_proj,show carrierProj r.T (carrierInc r.T (c x y)) = 0 from rfl,add_zero]

theorem fits_iff_solve (a : Pair d → Vec h) :
    Fits r a ↔ ∃ c, Solves r a c := by
  rw [fits_iff_system]
  constructor
  · rintro ⟨t,ht⟩
    have hx (x y) : ∃ w, carrierInc r.T w = t x y - sectionAt r a x y := by
      apply (carrier_exact r.T _).mp
      rw [map_sub,ht.proj,section_proj,sub_self]
    choose c hc using hx
    refine ⟨c,(initial_law r a c).mp ?_⟩
    have he : vary r (initial r) a c = t := by
      funext x y
      change sectionAt r a x y + carrierInc r.T (c x y) = _
      rw [hc,add_sub_cancel]
    rwa [he]
  · rintro ⟨c,hc⟩
    exact ⟨_,(initial_law r a c).mpr hc⟩

#print axioms fits_iff_solve

end Gruppen2048.Binary.Fourth.Layer
