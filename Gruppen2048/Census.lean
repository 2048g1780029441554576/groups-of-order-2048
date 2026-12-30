module

public import Gruppen2048.Boundary
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Der Schritt von Verteilungen über Profile zur Zahl der Isomorphietypen.
Die beiden Anforderungen an jede externe Zählung sind getrennt formuliert.
-/
@[expose] public section

namespace Gruppen2048

abbrev Shape := List ℕ
abbrev Table := List (Shape × ℕ)

noncomputable def profileCount (p : Shape) := Nat.card {t : T // profile t = p}

/-- Notwendige Bedingungen für die Klassen 2 bis 10. -/
abbrev Admissible (c : ℕ) (p : Shape) : Prop :=
  p.length = c ∧ p.sum = 11 ∧ 2 ≤ p.headD 0 ∧ ∀ x ∈ p, 0 < x

/-- Diese rein arithmetischen Bedingungen werden für jede Tabelle bewiesen. -/
abbrev Valid (c : ℕ) (rs : Table) (total : ℕ) : Prop :=
  (rs.map Prod.fst).Nodup ∧ (∀ r ∈ rs, Admissible c r.1 ∧ 0 < r.2) ∧
  (rs.map Prod.snd).sum = total

/-- Offene mathematische Aussagen. Die Tabelle soll sowohl für alle eingetragenen
Profile die korrekte Anzahl liefern als auch alle besetzten Profile erfassen. -/
structure Matches (c : ℕ) (rs : Table) : Prop where
  entries : ∀ r ∈ rs, profileCount r.1 = r.2
  omitted : ∀ p, Admissible c p → p ∉ rs.map Prod.fst → profileCount p = 0

theorem admissible_profile (t : T) (h : height t < 11) : Admissible (height t) (profile t) := by
  refine ⟨profile_length _, profile_sum _, ?_, profile_positive _⟩
  have he : (profile t).headD 0 = layer t 0 := by
    unfold profile
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (height_pos t).ne'
    rw [hn, List.range_succ_eq_map]
    rfl
  rw [he]
  exact first_ge_two t h

theorem profile_covered {rs : Table} {c n : ℕ} (hc : c < 11)
    (hv : Valid c rs n) (hm : Matches c rs) (t : T) :
    profile t ∈ rs.map Prod.fst ↔ height t = c := by
  constructor
  · intro hmemb
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hmemb
    rw [← profile_length, ← he]
    exact (hv.2.1 r hr).1.1
  · intro ht
    by_contra hn
    have h := admissible_profile t (ht.trans_lt hc)
    rw [ht] at h
    have hpos : 0 < profileCount (profile t) :=
      Nat.card_pos_iff.mpr ⟨⟨⟨t, rfl⟩⟩, inferInstance⟩
    exact hpos.ne' (hm.omitted _ h hn)

/-- Summe über die tatsächlich verschiedenen Fasern einer endlichen Abbildung. -/
theorem count_fibers {X Y : Type} [Finite X] [DecidableEq Y] (f : X → Y)
    (l : List Y) (hn : l.Nodup) (P : X → Prop) (h : ∀ x, f x ∈ l ↔ P x) :
    Nat.card {x // P x} = (l.map (fun y => Nat.card {x // f x = y})).sum := by
  classical
  let := Fintype.ofFinite X
  rw [← List.sum_toFinset _ hn]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact congrArg Finset.card (Finset.filter_congr (fun x _ => by simp only [List.mem_toFinset, h]))

theorem class_from_table {rs : Table} {c n : ℕ} (hc : c < 11)
    (hv : Valid c rs n) (hm : Matches c rs) : classCount c = n := by
  have h : classCount c = ((rs.map Prod.fst).map profileCount).sum :=
    count_fibers profile _ hv.1 (fun t => height t = c) (profile_covered hc hv hm)
  rw [h, List.map_map, List.map_congr_left (f := profileCount ∘ Prod.fst)
    (g := Prod.snd) (l := rs) hm.entries]
  exact hv.2.2

def classes : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- Vollständige Zerlegung, unabhängig von allen externen Zählwerten. -/
theorem partition_classes : numberOfGroups 2048 = (classes.map classCount).sum := by
  have h (t : T) : height t ∈ classes ↔ True := by
    have h₁ := height_pos t
    have h₂ := height_le t
    simp only [classes, List.mem_cons, List.not_mem_nil, or_false, iff_true]
    omega
  have hc := count_fibers height classes (by decide) (fun _ => True) h
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : T => True) (fun _ => trivial))).symm.trans hc

end Gruppen2048
