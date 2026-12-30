module

public import Gruppen2048.CyclicCount
public import Gruppen2048.MarkedLift
public import Gruppen2048.MarkedInvariant

/-! Die zentrale Hälfte jedes Profils (d,1,…,1) enthält genau d Typen. -/

@[expose] public section

namespace Gruppen2048

open Binary MarkedModel

variable {d h : ℕ}

theorem marked_iso {G H : Type} [Group G] [Group H]
    {p q : Marked d} {t : G} {s : H} {π : G →* V d} {ρ : H →* V d}
    (hh : 2 ≤ h) (hp : HasMarked p h t π) (hq : HasMarked q h s ρ) :
    Nonempty (G ≃* H) ↔ (markedRel d).r p q := by
  constructor
  · rintro ⟨e⟩
    exact MarkedInvariant.markedRel_of_mulEquiv (e := e) hh hp hq
      (by rw [hp.ker_eq_series, hq.ker_eq_series, series_iso])
  · rintro ⟨g,hl,hb⟩
    obtain ⟨e,_⟩ := MarkedLift.exists_equiv_of_marked hp hq g hl hb
    exact ⟨e⟩

theorem central_part_count (hs : d+h = 11) (hh : 2 ≤ h) :
    Nat.card (CentralPart d h) = d := by
  refine Eq.trans (count_models (markedRel d)
    (fun t => profile t = cyclicShape d h ∧ centralFirst t) (fun p => MarkedGroup p hh)
    (fun p => by rw [card_markedGroup, hs]; decide) ?_ ?_ ?_) (marked_count d)
  · intro p a e
    have hp := hasMarked_markedGroup p hh
    exact ⟨(cyclic_profile_iff a hs (by omega)).mpr
      (transfer_cyclic e.symm hp.series_cyclic hp.series_order),
      central_map e.symm hp.series_central⟩
  · rintro a ⟨hprofile,hcentral⟩
    obtain ⟨hc,ho⟩ := (cyclic_profile_iff a hs (by omega)).mp hprofile
    obtain ⟨p,t,π,hp⟩ := cyclic_marked (d := d) hh
      (by rw [hs]; exact order_law a) hc ho hcentral
    exact ⟨p,(marked_iso hh hp (hasMarked_markedGroup p hh)).mpr ((markedRel d).refl p)⟩
  · exact fun p q => marked_iso hh (hasMarked_markedGroup p hh) (hasMarked_markedGroup q hh)

theorem cyclic_count (hs : d+h = 11) (hh : 2 ≤ h) :
    profileCount (cyclicShape d h) = d + Nat.card (OtherPart d h) := by
  rw [split_cyclic, central_part_count hs hh]

end Gruppen2048
