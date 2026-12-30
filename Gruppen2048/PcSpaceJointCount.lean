module

public import Gruppen2048.PcSpaceFreeOne
public import Gruppen2048.PcSpaceJointProbe
public import Gruppen2048.PcSpaceLiftTotal

/-! Ein- und zweidimensionale Unterräume, die den ausgeschlossenen
Unterraum nur im Nullpunkt treffen. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

open Gruppen2048.PC.Plane

variable {e k n a b : ℕ} {ms gens u v : List (List ℕ)} {route : List (ℕ × ℕ)}

def singleValue (e k : ℕ) (m : List ℕ) :=
  powerCount (e+k) m [true] - jointPower e k m [true] []

theorem singleValue_eq {g : BasisChange (e+k)} {m : List ℕ} (h : Encodes g m) :
    freeInner (topPart e k).ker g 1 = singleValue e k m := by
  rw [freeInner_one, badFixed h, solutions_eq_power h]
  rfl

theorem RightTable.count_by_values (h : RightTable (e+k) n ms gens route)
    (hs : ms.all (topStable e) = true) (r : ℕ) (value : List ℕ → ℕ)
    (hv : ∀ (g : BasisChange (e+k)) (m : List ℕ), Encodes g m →
      (∀ x, x ∈ (topPart e k).ker ↔ g x ∈ (topPart e k).ker) →
      freeInner (topPart e k).ker g r = value m) :
    number (quotientAction e k n ms) (freePredicate (topPart e k).ker r) =
      (ms.map value).sum / (n * frames r r) := by
  classical
  let ρ := quotientAction e k n ms
  let := finite_basis (e+k)
  let := Fintype.ofFinite (rightGroup (family (e+k) n ms))
  obtain ⟨t,ht,he⟩ := h.uniform
  let : Nonempty (Fin n) := ⟨ht.id.choose⟩
  have hp := h.quotient_preserves hs
  have hsum : (∑ i, freeInner (topPart e k).ker (ρ (t i)) r) = (ms.map value).sum :=
    sum_from_list _ _ h.len (fun i => hv _ _ (he i) (hp (t i)))
  rw [free_by_family _ hp t ht.perm r, Fintype.card_fin, hsum]

theorem RightTable.count_pairs (h : RightTable (e+k) n ms gens route)
    (hs : ms.all (topStable e) = true) :
    number (quotientAction e k n ms) (freePredicate (topPart e k).ker 2) =
      (ms.map (pairValue e k)).sum / (n * 6) :=
  h.count_by_values hs 2 _ (fun _ _ he hp => pairValue_eq he hp)

theorem RightTable.count_singles (h : RightTable (e+k) n ms gens route)
    (hs : ms.all (topStable e) = true) :
    number (quotientAction e k n ms) (freePredicate (topPart e k).ker 1) =
      (ms.map (singleValue e k)).sum / (n * 1) :=
  h.count_by_values hs 1 _ (fun _ _ he _ => singleValue_eq he)

def valueTotal (f : List ℕ → ℕ) (u : List (List ℕ)) (a : ℕ) :=
  (u.map f).sum = a

variable {f : List ℕ → ℕ}

instance : Decidable (valueTotal f u a) := by unfold valueTotal; infer_instance

theorem valueTotal.append (ha : valueTotal f u a) (hb : valueTotal f v b) :
    valueTotal f (u ++ v) (a+b) := by
  unfold valueTotal at *
  rw [List.map_append,List.sum_append,ha,hb]

theorem valueTotal.divide (hu : valueTotal f u a) {w : ℕ} (he : a / w = b) :
    (u.map f).sum / w = b := by rw [show (u.map f).sum = a from hu, he]

end Gruppen2048.Binary.Space
