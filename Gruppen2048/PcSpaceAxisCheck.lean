module

public import Gruppen2048.PcSpaceCut
public import Gruppen2048.PcSpaceUniquePlane

/-! Die Wirkung auf den drei Punkten des ausgeschlossenen Unterraums. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

open Gruppen2048.PC.Plane

variable {e n : ℕ} {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}

theorem unpack_inj_bounded {d x y : ℕ} (hx : x < 2 ^ d) (hy : y < 2 ^ d)
    (he : unpack d x = unpack d y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · have key : ∀ a b : Bool, (if a then (1:F) else 0) = (if b then (1:F) else 0) → a = b := by decide
    exact key _ _ (congrFun he ⟨i,hi⟩)
  · have hpow : 2 ^ d ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (hx.trans_le hpow), Nat.testBit_eq_false_of_lt (hy.trans_le hpow)]

theorem Axis.code_lt (s : Axis) (e : ℕ) : s.code < 2 ^ (e+2) := by
  have hh : s.code < 2 ^ 2 := by cases s <;> decide
  exact hh.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem Axis.action_iff (s u : Axis) {g : BasisChange (e+2)} {cs : List ℕ}
    (h : Encodes g cs) :
    g (s.point e) = u.point e ↔ applyBits cs s.code = u.code := by
  rw [point,point,← h.apply]
  exact ⟨unpack_inj_bounded (applyBits_lt h.2.1 s.code) (u.code_lt e),congrArg (unpack _)⟩

def Axis.all : List Axis := [.first,.second,.both]

theorem Axis.mem_all (s : Axis) : s ∈ Axis.all := by cases s <;> decide

def keepsPlane (ms : List (List ℕ)) : Bool :=
  ms.all (fun m => Axis.all.all fun s => Axis.all.any fun u => applyBits m s.code == u.code)

def coversAxes (ms : List (List ℕ)) (xs : List Axis) : Bool :=
  Axis.all.all fun u => xs.any fun s => ms.any fun m => applyBits m s.code == u.code

def fixesAxis (s : Axis) (m : List ℕ) := applyBits m s.code == s.code

abbrev matAction (e n : ℕ) (ms : List (List ℕ)) :=
  (rightGroup (family (e+2) n ms)).subtype

namespace RightTable

variable (h : RightTable (e+2) n ms gens route)

include h

theorem action_mem (a : rightGroup (family (e+2) n ms)) :
    ∃ m ∈ ms, Encodes a.val m := by
  obtain ⟨i,hi⟩ := rightGroup_rep _ h.has_id a
  exact ⟨ms[i.val]!,route_entry_mem (by rw [h.len]; exact i.isLt),encodes_matrix hi (h.line i)⟩

theorem action_of_mem {m : List ℕ} (hm : m ∈ ms) :
    ∃ a : rightGroup (family (e+2) n ms), Encodes a.val m := by
  obtain ⟨t,_,he⟩ := h.uniform
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
  let j : Fin n := ⟨i,by rwa [← h.len]⟩
  have hget : ms[j.val]! = ms[i] := by
    change ms[i]! = ms[i]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact ⟨t j,hget ▸ he j⟩

theorem preserves (hk : keepsPlane ms = true) :
    Preserves (matAction e n ms) (dropTwo e).ker := by
  have hd (a : rightGroup (family (e+2) n ms)) (v : Vec (e+2)) (hv : v ∈ (dropTwo e).ker) :
      a.val v ∈ (dropTwo e).ker := by
    by_cases hz : v = 0
    · rw [hz,map_zero]
      exact Submodule.zero_mem _
    obtain ⟨s,rfl⟩ := Axis.plane_cases v hv hz
    obtain ⟨m,hm,he⟩ := h.action_mem a
    obtain ⟨u,_,hu⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hk _ hm) s s.mem_all)
    rw [(s.action_iff u he).mpr (eq_of_beq hu)]
    exact u.point_mem_plane e
  intro a v
  refine ⟨hd a v,fun h' => ?_⟩
  have hw := hd a⁻¹ (a.val v) h'
  change a.val.symm (a.val v) ∈ (dropTwo e).ker at hw
  rwa [a.val.symm_apply_apply] at hw

theorem covers {xs : List Axis} (hc : coversAxes ms xs = true) :
    ∀ v ∈ (dropTwo e).ker, v ≠ 0 →
      ∃ f ∈ xs.map (fun x => x.point e), ∃ a, matAction e n ms a f = v := by
  intro v hv hne
  obtain ⟨u,rfl⟩ := Axis.plane_cases v hv hne
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc u u.mem_all)
  obtain ⟨m,hm,hb⟩ := List.any_eq_true.mp h
  obtain ⟨a,ha⟩ := RightTable.action_of_mem ‹RightTable (e+2) n ms gens route› hm
  exact ⟨_,List.mem_map.mpr ⟨s,hs,rfl⟩,a,(s.action_iff u ha).mpr (eq_of_beq hb)⟩

theorem apart {xs : List Axis}
    (hn : xs.Pairwise (fun s u => ms.all (fun m => applyBits m s.code != u.code) = true)) :
    (xs.map (fun x => x.point e)).Pairwise (fun f g => ∀ a, matAction e n ms a f ≠ g) := by
  rw [List.pairwise_map]
  apply hn.imp
  intro s u hsu a he
  obtain ⟨m,hm,hg⟩ := h.action_mem a
  exact (bne_iff_ne.mp (List.all_eq_true.mp hsu _ hm)) ((s.action_iff u hg).mp he)

end RightTable

end Gruppen2048.Binary.Space
