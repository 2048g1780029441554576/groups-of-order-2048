module

public import Gruppen2048.PcFamily
public import Gruppen2048.PcShapeProfile
public import Gruppen2048.Census

/-!
Verbindung zwischen Aufzählungen von PC-Codes und der Zahl der Isomorphietypen
mit vorgegebenem Profil. Eine vollständige Liste von Codes liefert eine obere
Schranke, eine Liste realisierter und paarweise nicht isomorpher Codes eine
untere Schranke.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Deckt eine Liste von Codes alle Gruppen mit Profil `p` ab, so gibt es
höchstens so viele Isomorphietypen wie Codes. -/
theorem count_le_codes (p : List ℕ) (cs : List Code)
    (hc : ∀ (G : Type) [Group G] [Finite G], HasShape G p → ∃ rs ∈ cs, HasCode G rs) :
    profileCount p ≤ cs.length := by
  -- Zu jedem Typ gehören ein Vertreter und die Position eines passenden Codes.
  have key : ∀ t : {t : T // profile t = p}, ∃ i : Fin cs.length, ∃ a : Law 2048,
      isoType a = t.1 ∧ HasCode (Carrier a) (cs.get i) := by
    rintro ⟨t, ht⟩
    have hq : ∃ a : Law 2048, isoType a = t := Quotient.exists_rep t
    obtain ⟨a, rfl⟩ := hq
    have hs : HasShape (Carrier a) p := by
      rw [← ht]
      exact actual_shape a
    obtain ⟨rs, hm, hcode⟩ := hc (Carrier a) hs
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    exact ⟨i, a, rfl, by rw [hi]; exact hcode⟩
  choose f a ha hf using key
  -- Gleiche Codes erzwingen isomorphe Vertreter.
  have hinj : Function.Injective f := by
    intro s t h
    have h1 := hf s
    rw [h] at h1
    have h2 : isoType (a s) = isoType (a t) :=
      (isoType_eq_iff _ _).mpr (HasCode.equiv h1 (hf t))
    exact Subtype.ext ((ha s).symm.trans (h2.trans (ha t)))
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_fin] at h
  exact h

/-- Sind alle Codes einer doppelungsfreien Liste durch Gruppen mit Profil `p`
realisiert und legt jede Gruppe ihren Code in der Liste eindeutig fest, so gibt
es mindestens so viele Isomorphietypen wie Codes. -/
theorem codes_le_count (p : List ℕ) (cs : List Code) (hp : ∀ x ∈ p, 0 < x) (hs : p.sum = 11)
    (hr : ∀ rs ∈ cs, ∃ (G : Type) (_ : Group G), HasShape G p ∧ HasCode G rs)
    (hd : cs.Nodup)
    (hu : ∀ (G : Type) [Group G] (r s : Code),
      r ∈ cs → s ∈ cs → HasCode G r → HasCode G s → r = s) :
    cs.length ≤ profileCount p := by
  have hmem : ∀ i : Fin cs.length, cs.get i ∈ cs :=
    fun i => List.mem_iff_get.mpr ⟨i, rfl⟩
  -- Jeder Code wird durch eine Gruppentafel mit dem richtigen Profil vertreten.
  have key : ∀ i : Fin cs.length, ∃ t : {t : T // profile t = p}, ∃ a : Law 2048,
      isoType a = t.1 ∧ HasCode (Carrier a) (cs.get i) := by
    intro i
    obtain ⟨G, hG, hshape, hcode⟩ := hr (cs.get i) (hmem i)
    have hcard : Nat.card G = 2048 := by
      have h := shape_card hshape
      rw [hs] at h
      exact h.trans rfl
    have hfin : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨a, ⟨e⟩⟩ := represented G hcard
    have hprof : profile (isoType a) = p :=
      (shape_iff_profile a p hp).mp (shape_of_iso e.symm hshape)
    exact ⟨⟨isoType a, hprof⟩, a, rfl, HasCode.iso hcode e.symm⟩
  choose f a ha hf using key
  -- Gleiche Typen haben gleiche Codes, und die Liste ist doppelungsfrei.
  have hinj : Function.Injective f := by
    intro i j h
    have h1 : isoType (a i) = isoType (a j) :=
      (ha i).trans ((congrArg Subtype.val h).trans (ha j).symm)
    obtain ⟨e⟩ := (isoType_eq_iff _ _).mp h1
    exact List.nodup_iff_injective_get.mp hd
      (hu (Carrier (a j)) _ _ (hmem i) (hmem j) (HasCode.iso (hf i) e) (hf j))
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_fin] at h
  exact h

/-- Eine vollständige, realisierte und trennende Liste von Codes zählt die
Isomorphietypen mit Profil `p` genau. -/
theorem count_eq_codes (p : List ℕ) (cs : List Code) (hp : ∀ x ∈ p, 0 < x) (hs : p.sum = 11)
    (hc : ∀ (G : Type) [Group G] [Finite G], HasShape G p → ∃ rs ∈ cs, HasCode G rs)
    (hr : ∀ rs ∈ cs, ∃ (G : Type) (_ : Group G), HasShape G p ∧ HasCode G rs)
    (hd : cs.Nodup)
    (hu : ∀ (G : Type) [Group G] (r s : Code),
      r ∈ cs → s ∈ cs → HasCode G r → HasCode G s → r = s) :
    profileCount p = cs.length :=
  le_antisymm (count_le_codes p cs hc) (codes_le_count p cs hp hs hr hd hu)

end Gruppen2048.PC
