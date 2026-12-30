module

public import Gruppen2048.LayerTransport

/-! Die Faser über dem graduierten Rahmen, modulo allen Isomorphismen
mit identischer erster Schicht. Die Wirkung des Stabilisators ist auch
auf einer leeren Faser definiert. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

variable {d e h k : ℕ} {a : Frame d e h k}

abbrev Raw (a : Frame d e h k) := {p : Fourth.Label d e h k // base p = a}

def marked (a : Frame d e h k) : Setoid (Raw a) where
  r p q := Step p.val q.val 1
  iseqv := {
    refl := fun p => Step.refl p.val
    symm := fun hp => by simpa only [inv_one] using Step.symm hp
    trans := fun hp hq => by simpa only [one_mul] using Step.trans hp hq }

abbrev Fibre (a : Frame d e h k) := Quotient (marked a)

def point (p : Raw a) : Fibre a := Quotient.mk _ p

theorem point_eq (p q : Raw a) : point p = point q ↔ Step p.val q.val 1 := Quotient.eq

theorem move_exists (g : stab a) (p : Raw a) : ∃ q : Raw a, Step p.val q.val g.val := by
  have hp : Link (base p.val) a g.val := by rw [p.property]; exact g.property
  obtain ⟨q,hq,hs⟩ := hp.lift
  exact ⟨⟨q,hq⟩,hs⟩

noncomputable def act (g : stab a) (p : Fibre a) : Fibre a :=
  point (move_exists g p.out).choose

theorem act_iff (g : stab a) (p q : Raw a) :
    act g (point p) = point q ↔ Step p.val q.val g.val := by
  have hp : Step p.val (point p).out.val 1 :=
    (point_eq _ _).mp (Quotient.out_eq _).symm
  have ht := (move_exists g (point p).out).choose_spec
  have hx : Step p.val (move_exists g (point p).out).choose.val g.val := by
    simpa only [mul_one] using hp.trans ht
  rw [act,point_eq]
  exact ⟨fun h => by simpa only [one_mul] using hx.trans h,
    fun h => by simpa only [mul_inv_cancel] using hx.symm.trans h⟩

noncomputable instance action (a : Frame d e h k) : MulAction (stab a) (Fibre a) where
  smul := act
  one_smul x := by
    obtain ⟨p,rfl⟩ := Quotient.exists_rep x
    exact (act_iff 1 p p).mpr (Step.refl _)
  mul_smul g t x := by
    obtain ⟨p,rfl⟩ := Quotient.exists_rep x
    obtain ⟨q,hq⟩ := move_exists t p
    obtain ⟨r,hr⟩ := move_exists g q
    change act (g*t) (point p) = act g (act t (point p))
    rw [(act_iff t p q).mpr hq,(act_iff g q r).mpr hr]
    exact (act_iff _ _ _).mpr (hq.trans hr)

theorem smul_iff (g : stab a) (p q : Raw a) :
    g • point p = point q ↔ Step p.val q.val g.val := act_iff _ _ _

abbrev Orbits (a : Frame d e h k) := Quotient (MulAction.orbitRel (stab a) (Fibre a))

noncomputable def orbit (p : Raw a) : Orbits a := Quotient.mk _ (point p)

theorem orbit_onto (a : Frame d e h k) : Function.Surjective (orbit (a := a)) := by
  intro o
  obtain ⟨x,rfl⟩ := Quotient.exists_rep o
  obtain ⟨p,rfl⟩ := Quotient.exists_rep x
  exact ⟨p,rfl⟩

theorem orbit_eq (p q : Raw a) :
    orbit p = orbit q ↔ Nonempty (Fourth.Label.GroupOf p.val ≃* Fourth.Label.GroupOf q.val) := by
  rw [orbit,orbit,eq_comm,Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff,
    iso_iff_step]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g.val,(smul_iff g _ _).mp hg⟩
  · rintro ⟨P,hP⟩
    have hh := hP.link
    rw [p.property,q.property] at hh
    exact ⟨⟨P,hh⟩,(smul_iff _ _ _).mpr hP⟩

noncomputable def project : Fourth.Label.Types d e h k → Bases d e h k :=
  Quotient.lift (fun p => key (base p)) (by
    intro p q hp
    obtain ⟨P,hP⟩ := (iso_iff_step p q).mp ((Fourth.Label.iso_iff p q).mpr hp)
    exact key_eq.mpr ⟨P,hP.link⟩)

theorem choose_in_class (a : Frame d e h k) (t : Fourth.Label.Types d e h k)
    (ht : project t = key a) : ∃ p : Raw a, Quotient.mk (Fourth.Label.rel d e h k) p.val = t := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep t
  obtain ⟨P,hP⟩ := (key_eq (a := base p) (b := a)).mp ht
  obtain ⟨q,hq,hs⟩ := hP.lift
  exact ⟨⟨q,hq⟩,Eq.symm (Quotient.sound
    ((Fourth.Label.iso_iff p q).mp ((iso_iff_step p q).mpr ⟨P,hs⟩)))⟩

end Gruppen2048.Binary.Fourth.Layer
