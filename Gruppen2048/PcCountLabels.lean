module

public import Gruppen2048.PcRoutes

/-!
Zählung der Isomorphietypen mit vorgegebenem Profil durch abstrakte Marken.
Anders als in `PcCard` müssen die Marken keine PC-Codes sein: Es genügt eine
isomorphieinvariante Eigenschaft `P G c`, die jede Gruppe mit Profil `p` bis
auf Isomorphie festlegt. Entscheidbarkeit wird nirgends vorausgesetzt.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Schließen sich verschiedene Positionen der Liste paarweise aus, so trägt
eine Gruppe mit Profil `p` höchstens an einer Position eine passende Marke. -/
theorem label_index_unique {α : Type} (p : List ℕ) (cs : List α)
    (P : (G : Type) → [Group G] → α → Prop)
    (hd : cs.Pairwise (fun a b => ∀ {G : Type} [Group G] [Finite G],
      HasShape G p → P G a → P G b → False))
    {G : Type} [Group G] [Finite G] (hg : HasShape G p) {i j : Fin cs.length}
    (h1 : P G (cs.get i)) (h2 : P G (cs.get j)) : i = j := by
  have hd' := List.pairwise_iff_getElem.mp hd
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · exact (hd' i.1 j.1 i.2 j.2 hij hg h1 h2).elim
  · exact Fin.ext hij
  · exact (hd' j.1 i.1 j.2 i.2 hij hg h2 h1).elim

/-- Trägt jede Gruppe mit Profil `p` eine Marke aus der Liste und sind Gruppen
mit gleicher Marke isomorph, so gibt es höchstens so viele Isomorphietypen wie
Marken. -/
theorem count_le_labels {α : Type} (p : List ℕ) (cs : List α)
    (P : (G : Type) → [Group G] → α → Prop)
    (hc : ∀ (G : Type) [Group G] [Finite G], HasShape G p → ∃ c ∈ cs, P G c)
    (hu : ∀ {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {c : α}, c ∈ cs →
      HasShape G p → HasShape H p → P G c → P H c → Nonempty (G ≃* H)) :
    profileCount p ≤ cs.length := by
  have hmem : ∀ i : Fin cs.length, cs.get i ∈ cs :=
    fun i => List.mem_iff_get.mpr ⟨i, rfl⟩
  -- Zu jedem Typ gehören ein Vertreter und die Position einer passenden Marke.
  have key : ∀ t : {t : T // profile t = p}, ∃ i : Fin cs.length, ∃ a : Law 2048,
      isoType a = t.1 ∧ HasShape (Carrier a) p ∧ P (Carrier a) (cs.get i) := by
    rintro ⟨t, ht⟩
    have hq : ∃ a : Law 2048, isoType a = t := Quotient.exists_rep t
    obtain ⟨a, rfl⟩ := hq
    have hshape : HasShape (Carrier a) p := by
      rw [← ht]
      exact actual_shape a
    obtain ⟨c, hm, hlabel⟩ := hc (Carrier a) hshape
    obtain ⟨i, hget⟩ := List.mem_iff_get.mp hm
    exact ⟨i, a, rfl, hshape, by rw [hget]; exact hlabel⟩
  choose f a ha hg hf using key
  -- Gleiche Marken erzwingen isomorphe Vertreter.
  have hinj : Function.Injective f := by
    intro s t h
    have h1 := hf s
    rw [h] at h1
    have h2 : isoType (a s) = isoType (a t) :=
      (isoType_eq_iff _ _).mpr (hu (hmem (f t)) (hg s) (hg t) h1 (hf t))
    exact Subtype.ext ((ha s).symm.trans (h2.trans (ha t)))
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_fin] at h
  exact h

/-- Ist jede Marke der Liste durch eine Gruppe mit Profil `p` realisiert, sind
die Marken isomorphieinvariant und schließen sie sich paarweise aus, so gibt es
mindestens so viele Isomorphietypen wie Marken. -/
theorem labels_le_count {α : Type} (p : List ℕ) (cs : List α)
    (P : (G : Type) → [Group G] → α → Prop)
    (hp : ∀ x ∈ p, 0 < x) (hs : p.sum = 11)
    (hr : ∀ c ∈ cs, ∃ (G : Type) (_ : Group G), HasShape G p ∧ P G c)
    (hi : ∀ {G H : Type} [Group G] [Group H] {c : α}, P G c → (G ≃* H) → P H c)
    (hd : cs.Pairwise (fun a b => ∀ {G : Type} [Group G] [Finite G],
      HasShape G p → P G a → P G b → False)) :
    cs.length ≤ profileCount p := by
  have hmem : ∀ i : Fin cs.length, cs.get i ∈ cs :=
    fun i => List.mem_iff_get.mpr ⟨i, rfl⟩
  -- Jede Marke wird durch eine Gruppentafel mit dem richtigen Profil vertreten.
  have key : ∀ i : Fin cs.length, ∃ t : {t : T // profile t = p}, ∃ a : Law 2048,
      isoType a = t.1 ∧ HasShape (Carrier a) p ∧ P (Carrier a) (cs.get i) := by
    intro i
    obtain ⟨G, hG, hshape, hlabel⟩ := hr (cs.get i) (hmem i)
    have hcard : Nat.card G = 2048 := by
      have h := shape_card hshape
      rw [hs] at h
      exact h.trans rfl
    have hfin : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨a, ⟨e⟩⟩ := represented G hcard
    have hshape' : HasShape (Carrier a) p := shape_of_iso e.symm hshape
    have hprof : profile (isoType a) = p := (shape_iff_profile a p hp).mp hshape'
    exact ⟨⟨isoType a, hprof⟩, a, rfl, hshape', hi hlabel e.symm⟩
  choose f a ha hg hf using key
  -- Gleiche Typen tragen beide Marken, also stimmen die Positionen überein.
  have hinj : Function.Injective f := by
    intro i j h
    have h1 : isoType (a i) = isoType (a j) :=
      (ha i).trans ((congrArg Subtype.val h).trans (ha j).symm)
    obtain ⟨e⟩ := (isoType_eq_iff _ _).mp h1
    have h2 : P (Carrier (a j)) (cs.get i) := hi (hf i) e
    exact label_index_unique p cs P hd (hg j) h2 (hf j)
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_fin] at h
  exact h

/-- Eine vollständige, realisierte und trennende Liste von Marken zählt die
Isomorphietypen mit Profil `p` genau. -/
theorem count_eq_labels {α : Type} (p : List ℕ) (cs : List α)
    (P : (G : Type) → [Group G] → α → Prop)
    (hp : ∀ x ∈ p, 0 < x) (hs : p.sum = 11)
    (hc : ∀ (G : Type) [Group G] [Finite G], HasShape G p → ∃ c ∈ cs, P G c)
    (hr : ∀ c ∈ cs, ∃ (G : Type) (_ : Group G), HasShape G p ∧ P G c)
    (hi : ∀ {G H : Type} [Group G] [Group H] {c : α}, P G c → (G ≃* H) → P H c)
    (hu : ∀ {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {c : α}, c ∈ cs →
      HasShape G p → HasShape H p → P G c → P H c → Nonempty (G ≃* H))
    (hd : cs.Pairwise (fun a b => ∀ {G : Type} [Group G] [Finite G],
      HasShape G p → P G a → P G b → False)) :
    profileCount p = cs.length := by
  apply le_antisymm
  · apply count_le_labels p cs P hc
    intro G H _ _ _ _ c hm hG hH h1 h2
    exact hu hm hG hH h1 h2
  · refine labels_le_count p cs P hp hs hr ?_ hd
    intro G H _ _ c h e
    exact hi h e

end Gruppen2048.PC
