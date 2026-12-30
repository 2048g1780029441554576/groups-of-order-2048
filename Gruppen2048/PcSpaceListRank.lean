module

public import Gruppen2048.PcSpaceRestrict
public import Gruppen2048.PcSpaceSumFilter
public import Gruppen2048.PcSpaceFour

/-! Bahnenzahlen aus gefilterten und projizierten Matrixlisten. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {A : Type} [Group A] {n d : ℕ} {ms : List (List ℕ)}

def valueAt (d k : ℕ) (g : List ℕ) : ℕ :=
  match k with
  | 1 => valueOne d g
  | 2 => valueTwo d g
  | 3 => valueThree d g
  | 4 => valueFour d g
  | _ => 0

theorem innerSum_at {k : ℕ} {g : BasisChange d} {cs : List ℕ}
    (h : Encodes g cs) (hk : 1 ≤ k) (hle : k ≤ 4) : innerSum g k = valueAt d k cs := by
  have hh : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hh with rfl | rfl | rfl | rfl
  · exact innerSum_1 h
  · exact innerSum_2 h
  · exact innerSum_3 h
  · exact innerSum_4 h

def listOrbits (d k : ℕ) (ms : List (List ℕ)) :=
  (ms.map (valueAt d k)).sum / (ms.length * frames k k)

def listRanks (d k : ℕ) (ms : List (List ℕ)) :=
  listOrbits d k ms - listOrbits d (k-1) ms

structure Uniform (t : Fin n → A) : Prop where
  id : ∃ i, t i = 1
  perm : ∀ a : A, ∃ σ : Equiv.Perm (Fin n), ∀ i, t i * a = t (σ i)

variable [Finite A] {t : Fin n → A}

theorem Uniform.orbits (h : Uniform t) (hl : ms.length = n)
    (ρ : A →* BasisChange d) (op : List ℕ → List ℕ)
    (he : ∀ i, Encodes (ρ (t i)) (op ms[i.val]!))
    {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ 4) :
    allOrbits ρ k = listOrbits d k (ms.map op) := by
  let : Fintype A := Fintype.ofFinite A
  let : Nonempty (Fin n) := ⟨h.id.choose⟩
  have hsum : (∑ i, innerSum (ρ (t i)) k) = (ms.map (valueAt d k ∘ op)).sum :=
    sum_from_list _ _ hl (fun i => innerSum_at (he i) hk hle)
  rw [orbits_by_family ρ t h.perm k,hsum,Fintype.card_fin,listOrbits,List.map_map,List.length_map,hl]

theorem Uniform.filtered (h : Uniform t) (hl : ms.length = n)
    (H : Subgroup A) (test : List ℕ → Bool)
    (hp : ∀ i : Fin n, t i ∈ H ↔ test ms[i.val]! = true)
    (ρ : H →* BasisChange d) (op : List ℕ → List ℕ)
    (he : ∀ i : {i : Fin n // t i ∈ H}, Encodes (ρ (subtable H t i)) (op ms[i.val.val]!))
    {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ 4) :
    allOrbits ρ k = listOrbits d k ((ms.filter test).map op) := by
  let : Fintype {i : Fin n // t i ∈ H} := Fintype.ofFinite _
  have hsum : (∑ i, innerSum (ρ (subtable H t i)) k) =
      ((ms.filter test).map (valueAt d k ∘ op)).sum :=
    sum_from_filter (p := fun i => t i ∈ H) _ _ test hl hp (fun i => innerSum_at (he i) hk hle)
  rw [subtable_orbits H t h.perm h.id ρ k,hsum,
    card_from_filter (p := fun i => t i ∈ H) test hl hp,listOrbits,List.map_map,List.length_map]

end Gruppen2048.Binary.Space
