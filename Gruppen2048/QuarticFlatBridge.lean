module

public import Gruppen2048.QuarticFlatComplete
public import Gruppen2048.QuarticFlatTransport
public import Gruppen2048.QuarticFlatOrbits
public import Gruppen2048.ChainBridge

/-! The point orbits count precisely the flat labels, independently of the first dimension. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat

open Third

theorem rows_of_point {n : ℕ} (a : Point n) :
    ∃ (p : Rows (n+1) 2) (b : Vec 2), a.Spans b ∧ Nonempty (a.GroupOf b ≃* Label.GroupOf p.val) := by
  obtain ⟨b,hb⟩ := a.spans_exists
  obtain ⟨p,⟨i⟩⟩ := Label.complete (a.shape b hb)
  exact ⟨⟨p,(rows_iff p).mpr ((a.elementary b).map i.symm)⟩,b,hb,⟨i.symm⟩⟩

theorem bridge (n : ℕ) : Nat.card (Types (n+1) 2) = Nat.card (Orbits n) := by
  choose p b hb hi using fun a : Point n => rows_of_point a
  have key (a c : Point n) :
      MulAction.orbitRel (Changes n 2) (Point n) a c ↔ rel (n+1) 2 (p a) (p c) := by
    change _ ↔ Label.Related (p a).val (p c).val
    rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff,← Point.iso_iff (hb c) (hb a),
      ← Label.iso_iff]
    exact ⟨fun ⟨j⟩ => ⟨((hi a).some.symm.trans j.symm).trans (hi c).some⟩,
      fun ⟨j⟩ => ⟨((hi c).some.trans j.symm).trans (hi a).some.symm⟩⟩
  let f : Orbits n → Types (n+1) 2 := Quotient.map p fun a c h => (key a c).mp h
  have inj : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a c h
    exact Quotient.sound ((key a c).mpr (Quotient.exact h))
  have onto : Function.Surjective f := by
    intro x
    refine Quotient.inductionOn x ?_
    intro q
    obtain ⟨a,d,hd,⟨j⟩⟩ := complete q
    refine ⟨Quotient.mk _ a,Quotient.sound ?_⟩
    change Label.Related (p a).val q.val
    exact (Label.iso_iff _ _).mp ⟨((hi a).some.symm.trans
      (a.choice_iso d hd (hb a)).some).trans j⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm

theorem target_7211 : Nat.card (Target 7 2) = 200 := by
  rw [count_7211,bridge 6,orbits6]

theorem profile_7211 (h : Nat.card (Chain.FallTypes 0 7 1) = 52518) :
    profileCount [7,2,1,1] = 52718 :=
  (Chain.profile_fall 7 1 0 (by decide +kernel)).trans (by
    change Nat.card (Chain.FallTypes 0 7 1) + Nat.card (Target 7 2) = _
    rw [h,target_7211])

end Gruppen2048.Binary.Fourth.Flat
