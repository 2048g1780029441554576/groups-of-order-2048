module

public import Gruppen2048.CubicWideMinimalVerified
public import Gruppen2048.CubicWideWitnessTables5

/-! Interface between the independent mass and descendant certificates.
The two lists may have different orders. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Minimal

open Pairing

abbrev Key := List ℕ × ℕ × ℕ
abbrev Result := Key × ℕ

def key (u : Entry) : Key := (u.row.rs,u.row.stab,u.count)

def Counted (r : ℕ) (u : Result) : Prop :=
  ∀ s : Family 5 r, SolveRows places_good5 s u.1.1 →
    Nat.card (parent s) = u.1.2.1 → Nat.card (MinimalPlanes s 2) = u.1.2.2 →
    supportTotal s 4 2 = u.2

open scoped Classical in
noncomputable def value (L : List Result) (k : Key) : ℕ :=
  if hv : ∃ v, (k,v) ∈ L then hv.choose else 0

theorem value_mem {L : List Result} {k : Key} (hk : k ∈ L.map Prod.fst) :
    (k,value L k) ∈ L := by
  classical
  obtain ⟨⟨a,b⟩,hab,he⟩ := List.mem_map.mp hk
  change a = k at he
  subst a
  have h : ∃ v, (k,v) ∈ L := ⟨b,hab⟩
  rw [value,dite_eq_left h]
  exact h.choose_spec

theorem finish {r : ℕ} {W : List Entry} {L : List Result} (hw : Verified places_good5 r W)
    (hl : (W.map key).Perm (L.map Prod.fst)) (hv : ∀ u ∈ L, Counted r u) :
    ∃ s : Fin W.length → Family 5 r,
      (∀ a : Root 5 r 2, ∃! i, Nonempty (ToRows (s i) a.val.E)) ∧
      (∑ i, supportTotal (s i) 4 2) = (L.map Prod.snd).sum := by
  obtain ⟨s,hs,hc⟩ := hw
  have hi (i : Fin W.length) : supportTotal (s i) 4 2 = value L (key (W.get i)) :=
    hv _ (value_mem (hl.mem_iff.mp (List.mem_map.mpr ⟨_,W.get_mem i,rfl⟩))) _
      (hs i).1 (hs i).2.1 (hs i).2.2
  have he : (L.map Prod.fst).map (value L) = L.map Prod.snd := by
    rw [List.map_map]
    refine List.map_congr_left fun u hu => ?_
    have hm := hl.mem_iff.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)
    obtain ⟨w,hw,heq⟩ := List.mem_map.mp hm
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
    change value L u.1 = u.2
    rw [← heq,← hi]
    have hh := hv u hu (s i)
    rw [← heq] at hh
    exact hh (hs i).1 (hs i).2.1 (hs i).2.2
  refine ⟨s,hc,?_⟩
  rw [← he,← (hl.map (value L)).sum_eq,List.map_map,← Fin.sum_univ_getElem]
  refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i => ?_
  rw [List.getElem_map]
  exact hi i

#print axioms finish

end Gruppen2048.Binary.Third.Wide.Minimal
