module

public import Gruppen2048.PcHom
public import Gruppen2048.PcExtend

/-!
# Projektion einer angehobenen Präsentation

Umkehrung zu `Presents.extend`: Ist `ss` eine syntaktische Anhebung von `rs` und
präsentieren beide Codes Gruppen `G` und `H`, so gibt es einen surjektiven
Homomorphismus `G →* H`, dessen Kern aus `1` und dem letzten Erzeuger besteht.
Dieser letzte Erzeuger ist nichttrivial und zentral.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ### Anhängen des trivialen Elements -/

/-- Beide Anhebungen eines Wortes haben denselben Wert, wenn der neue
Erzeuger trivial ist. -/
theorem word_append_one {H : Type} [Group H] {xs : List H} {a b : ℕ}
    (ha : a < 2 ^ xs.length) (h : LiftWord xs.length a b) :
    word (xs ++ [(1 : H)]) b = word xs a := by
  rcases h with rfl | rfl
  · exact (Extension.append_word xs 1 _ ha).1
  · exact (Extension.append_word xs 1 _ ha).2.trans (one_mul _)

/-- Listenfassung von `word_append_one`. -/
theorem map_word_append_one {H : Type} [Group H] {xs : List H} {as bs : List ℕ}
    (h : List.Forall₂ (LiftWord xs.length) as bs) (ha : ∀ a ∈ as, a < 2 ^ xs.length) :
    bs.map (word (xs ++ [(1 : H)])) = as.map (word xs) := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [List.forall_mem_cons] at ha
    rw [List.map_cons, List.map_cons, word_append_one ha.1 h, ih ha.2]

/-- Erfüllt `xs` die Relationen von `rs`, so erfüllt `xs ++ [1]` die Relationen
jeder Anhebung von `rs`. -/
theorem LiftOf.relations_append_one {H : Type} [Group H] {rs ss : Code}
    (hl : LiftOf rs ss) (hb : Bounded rs) :
    ∀ xs : List H, Relations rs xs → Relations ss (xs ++ [(1 : H)]) := by
  induction hl with
  | nil =>
    intro xs hr
    cases xs with
    | nil => simp [Relations, word]
    | cons x xs => exact False.elim hr
  | @cons r s rs ss hl hs ih =>
    intro xs hr
    cases xs with
    | nil => exact False.elim hr
    | cons x xs =>
      obtain ⟨hb', _, hsq, him⟩ := hb
      obtain ⟨hr', hq, hi⟩ := hr
      obtain ⟨hq', us, hu, hw⟩ := hs
      have he : xs.length = rs.length := Relations.length hr'
      rw [← he] at hsq him hq' hu hw
      have hone : x * 1 * x⁻¹ = 1 := by rw [mul_one, mul_inv_cancel]
      have hlast : word (xs ++ [(1 : H)]) (2 ^ xs.length) = 1 :=
        Extension.append_last xs 1
      rw [List.cons_append, Relations]
      refine ⟨ih hb' xs hr', hq.trans (word_append_one hsq hq').symm, ?_⟩
      rw [hu, List.map_append, List.map_append, hi, map_word_append_one hw him]
      simp only [List.map_cons, List.map_nil, hone, hlast]

/-! ### Normalwörter und das letzte Bit -/

/-- In einer präsentierten Gruppe hat nur das leere Normalwort den Wert `1`. -/
theorem Presents.eq_zero_of_word_eq_one {G : Type} [Group G] {rs : Code} {xs : List G}
    (hp : Presents rs xs) {a : ℕ} (ha : a < 2 ^ rs.length) (h : word xs a = 1) :
    a = 0 := by
  have he : (⟨a, ha⟩ : Fin (2 ^ rs.length)) = ⟨0, Nat.two_pow_pos _⟩ := by
    apply hp.bij.1
    change word xs a = word xs 0
    rw [h, word_zero]
  exact congrArg Fin.val he

/-- Zerlegung eines Normalwortes nach dem Bit des letzten Erzeugers. -/
theorem exists_low_word {G : Type} [Group G] (ys : List G) (z : G) (n : ℕ)
    (hn : n < 2 ^ (ys.length + 1)) :
    ∃ a, a < 2 ^ ys.length ∧
      (word (ys ++ [z]) n = word ys a ∨ word (ys ++ [z]) n = z * word ys a) := by
  by_cases h : n < 2 ^ ys.length
  · exact ⟨n, h, Or.inl (Extension.append_word ys z n h).1⟩
  · have hle : 2 ^ ys.length ≤ n := Nat.le_of_not_lt h
    have ha : n - 2 ^ ys.length < 2 ^ ys.length := by
      rw [pow_succ] at hn
      omega
    have hw := (Extension.append_word ys z (n - 2 ^ ys.length) ha).2
    rw [Nat.sub_add_cancel hle] at hw
    exact ⟨n - 2 ^ ys.length, ha, Or.inr hw⟩

/-! ### Die Projektion -/

/-- Umkehrung zu `Presents.extend`: Eine präsentierte Anhebung ist eine zentrale
Erweiterung mit Kern `{1, z}`, wobei `z` der letzte Erzeuger ist. -/
theorem Presents.project {G H : Type} [Group G] [Group H] {rs ss : Code}
    {xs : List H} {ys : List G} {z : G} (hp : Presents rs xs)
    (hq : Presents ss (ys ++ [z])) (hb : Bounded rs) (hl : LiftOf rs ss) :
    ∃ π : G →* H, Function.Surjective π ∧ ys.map π = xs ∧ z ≠ 1 ∧
      z ∈ Subgroup.center G ∧ (∀ u : G, π u = 1 ↔ u = 1 ∨ u = z) := by
  have hr : Relations ss (xs ++ [(1 : H)]) := hl.relations_append_one hb xs hp.rels
  obtain ⟨π, hπ⟩ : ∃ π : G →* H, (ys ++ [z]).map π = xs ++ [(1 : H)] :=
    ⟨hq.lift hr, hq.map_lift hr⟩
  rw [List.map_append] at hπ
  have hsplit := List.append_inj' hπ rfl
  have hys : ys.map π = xs := hsplit.1
  have hπz : π z = 1 := by simpa using hsplit.2
  -- Beide Erzeugerlisten unterscheiden sich in der Länge um eins.
  have hlen : ys.length = rs.length := by
    have h := Relations.length hq.rels
    rw [List.length_append, List.length_singleton, hl.length] at h
    omega
  have hsurj : Function.Surjective π := by
    intro x
    obtain ⟨n, hn⟩ := hp.exists_word_eq x
    refine ⟨word ys n, ?_⟩
    rw [← word_map π ys n, hys, hn]
  -- Der letzte Erzeuger gehört zum Normalwort `2 ^ ys.length` und nicht zu `0`.
  have hz : z ≠ 1 := by
    intro h
    have hlt : 2 ^ ys.length < 2 ^ ss.length := by
      rw [hl.length, hlen]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
    have h0 : 2 ^ ys.length = 0 :=
      hq.eq_zero_of_word_eq_one hlt ((Extension.append_last ys z).trans h)
    exact (Nat.two_pow_pos ys.length).ne' h0
  have hker : ∀ u : G, π u = 1 ↔ u = 1 ∨ u = z := by
    intro u
    constructor
    · intro hu1
      obtain ⟨⟨n, hn⟩, hu⟩ := hq.bij.2 u
      change word (ys ++ [z]) n = u at hu
      have hn' : n < 2 ^ (ys.length + 1) := by
        rw [hlen, ← hl.length]
        exact hn
      obtain ⟨a, ha, h⟩ := exists_low_word ys z n hn'
      have ha' : a < 2 ^ rs.length := by
        rw [← hlen]
        exact ha
      -- Auf den Wörtern ohne letztes Bit ist die Projektion injektiv.
      have hlow : π (word ys a) = 1 → word ys a = 1 := by
        intro h1
        rw [← word_map π ys a, hys] at h1
        rw [hp.eq_zero_of_word_eq_one ha' h1, word_zero]
      rcases h with h | h
      · left
        have hua : u = word ys a := hu.symm.trans h
        rw [hua] at hu1
        exact hua.trans (hlow hu1)
      · right
        have huz : u = z * word ys a := hu.symm.trans h
        rw [huz, map_mul, hπz, one_mul] at hu1
        rw [huz, hlow hu1, mul_one]
    · intro h
      rcases h with h | h
      · rw [h, map_one]
      · rw [h, hπz]
  -- Ein Konjugat von `z` liegt im Kern und ist nicht trivial, also gleich `z`.
  have hc : z ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hconj : π (g * z * g⁻¹) = 1 := by
      rw [map_mul, map_mul, hπz, mul_one, map_inv, mul_inv_cancel]
    rcases (hker _).mp hconj with h | h
    · exact absurd (mul_left_cancel ((mul_inv_eq_one.mp h).trans (mul_one g).symm)) hz
    · exact mul_inv_eq_iff_eq_mul.mp h
  exact ⟨π, hsurj, hys, hz, hc, hker⟩

/-! ### Charakterisierung der zentralen Erweiterungen -/

/-- Jede nichtleere Liste besitzt ein letztes Element. -/
theorem exists_eq_append_singleton {A : Type} (l : List A) (h : l ≠ []) :
    ∃ (ys : List A) (z : A), l = ys ++ [z] := by
  induction l with
  | nil => exact absurd rfl h
  | cons x l ih =>
    cases l with
    | nil => exact ⟨[], x, rfl⟩
    | cons y l =>
      obtain ⟨ys, z, he⟩ := ih (List.cons_ne_nil y l)
      exact ⟨x :: ys, z, by rw [he, List.cons_append]⟩

/-- Eine Gruppe besitzt genau dann eine Präsentation durch eine Anhebung von `rs`,
wenn sie eine zentrale Erweiterung von `H` mit einem Kern der Ordnung zwei ist. -/
theorem Presents.exists_liftOf_iff {G H : Type} [Group G] [Group H] {rs : Code}
    {xs : List H} (hp : Presents rs xs) (hb : Bounded rs) :
    (∃ (ss : Code) (zs : List G), LiftOf rs ss ∧ Presents ss zs) ↔
      ∃ (π : G →* H) (z : G), Function.Surjective π ∧ z ≠ 1 ∧
        z ∈ Subgroup.center G ∧ (∀ u : G, π u = 1 ↔ u = 1 ∨ u = z) := by
  constructor
  · rintro ⟨ss, zs, hl, hq⟩
    have hne : zs ≠ [] := by
      intro h
      have hlen := Relations.length hq.rels
      rw [h, List.length_nil, hl.length] at hlen
      omega
    obtain ⟨ys, z, he⟩ := exists_eq_append_singleton zs hne
    rw [he] at hq
    obtain ⟨π, hπ, _, hz, hc, hk⟩ := hp.project hq hb hl
    exact ⟨π, z, hπ, hz, hc, hk⟩
  · rintro ⟨π, z, hπ, hz, hc, hk⟩
    obtain ⟨ys, ss, _, hl, _, hq⟩ := hp.exists_extension hb π hπ z hz hc hk
    exact ⟨ss, ys ++ [z], hl, hq⟩

end Gruppen2048.PC
