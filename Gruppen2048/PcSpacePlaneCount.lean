module

public import Gruppen2048.PcSpacePointTerm

/-! Die vierdimensionalen Unterräume, die die erste Ebene meiden. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

open Gruppen2048.PC.Plane

variable {e n : ℕ} {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}

theorem RightTable.count_plane (h : RightTable (e+2) n ms gens route)
    (hk : keepsPlane ms = true) (xs : List Axis)
    (hc : coversAxes ms xs = true)
    (hn : xs.Pairwise (fun s u => ms.all (fun m => applyBits m s.code != u.code) = true)) :
    number (matAction e n ms) (fun U => rankOf U = 4 ∧ Disjoint (dropTwo e).ker U) =
      planeCount e ms xs := by
  let ρ := matAction e n ms
  let K := (dropTwo e).ker
  let := finite_basis (e+2)
  have hp := h.preserves hk
  obtain ⟨t,ht,he⟩ := h.uniform
  obtain ⟨σ,hs⟩ := descends ρ (dropTwo e) (dropTwo_surjective e) (fun a x => (hp a x).mp)
  have hu := unique_of_rank_two (dropTwo_rank e)
  have hne : K ≠ ⊥ := fun h0 => by
    have hz : rankOf K = 0 := Submodule.finrank_eq_zero.mpr h0
    exact (by decide : (2:ℕ) ≠ 0) ((dropTwo_rank e).symm.trans hz)
  have hx : ∀ f ∈ xs.map (fun x => x.point e), f ∈ K ∧ f ≠ 0 := by
    intro f hf
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hf
    exact ⟨s.point_mem_plane e,s.point_ne e⟩
  have ha := containing_rank ρ σ (dropTwo e) (dropTwo_surjective e) hs 1
  rw [dropTwo_rank] at ha
  change number ρ (fun U => rankOf U = 4 ∧ K ≤ U) = allOrbits σ 2 - allOrbits σ 1 at ha
  have hmap : (xs.map (fun x => x.point e)).map (pointTerm ρ K 4) =
      xs.map (axisContribution e ms) := by
    rw [List.map_map]
    exact List.map_congr_left (fun s _ => pointTerm_eq ρ hp t ht h.len he s)
  have h0 (i : Fin n) : Encodes (ρ (t i)) (id ms[i.val]!) := he i
  have hq (i : Fin n) := encodes_cutPlane (h0 i) (hs (t i))
  rw [exclusion hp hu hne 4 _ hx (h.covers hc) (h.apart hn),hmap,ha]
  have h4 : number ρ (fun U => rankOf U = 4) = allOrbits ρ 4 - allOrbits ρ 3 := exact_rank ρ 3
  rw [h4,ht.orbits h.len ρ id h0 (k := 4) (by decide) (by decide),
    ht.orbits h.len ρ id h0 (k := 3) (by decide) (by decide),List.map_id,
    ht.orbits h.len σ (cutPlane e) hq (k := 2) (by decide) (by decide),
    ht.orbits h.len σ (cutPlane e) hq (k := 1) (by decide) (by decide)]
  rfl

end Gruppen2048.Binary.Space
