module

public import Gruppen2048.PcBase

/-!
# Anheben einer Präsentation über einem zentralen Kern der Ordnung zwei

Ein altes Wort auf n Erzeugern hat zwei mögliche Urbilder. Sie unterscheiden
sich im Bit 2ⁿ des neuen Erzeugers. In jeder Zeile wird außerdem die feste
Konjugationsregel für den zentralen Erzeuger angehängt. Die zusätzliche
letzte Zeile schreibt sein Quadrat als leeres Wort.
-/

@[expose] public section

namespace Gruppen2048.PC

def LiftWord (n a b : ℕ) : Prop := b = a ∨ b = a + 2 ^ n

def LiftRow (n : ℕ) (r s : Row) : Prop :=
  LiftWord n r.sq s.sq ∧
    ∃ us, s.images = us ++ [2 ^ n] ∧ List.Forall₂ (LiftWord n) r.images us

inductive LiftOf : Code → Code → Prop
  | nil : LiftOf [] [⟨0, []⟩]
  | cons {r s : Row} {rs ss : Code} :
      LiftOf rs ss → LiftRow rs.length r s → LiftOf (r :: rs) (s :: ss)

variable {rs ss : Code}

theorem LiftOf.length (h : LiftOf rs ss) : ss.length = rs.length + 1 := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons, List.length_cons, ih]

theorem LiftWord.lt {n a b : ℕ} (h : LiftWord n a b) (ha : a < 2 ^ n) :
    b < 2 ^ (n + 1) := by
  rw [pow_succ]
  rcases h with rfl | rfl <;> omega

private theorem bounds_list {n : ℕ} {us vs : List ℕ}
    (h : List.Forall₂ (LiftWord n) us vs) (hu : ∀ a ∈ us, a < 2 ^ n) :
    ∀ b ∈ vs, b < 2 ^ (n + 1) := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    rw [List.forall_mem_cons] at hu ⊢
    exact ⟨h.lt hu.1, ih hu.2⟩

theorem LiftOf.bounded (h : LiftOf rs ss) (hb : Bounded rs) : Bounded ss := by
  induction h with
  | nil => simp [Bounded]
  | @cons r s rs ss hl hr ih =>
    obtain ⟨hb, hlen, hs, hi⟩ := hb
    obtain ⟨hq, us, hu, hw⟩ := hr
    rw [Bounded, hu, hl.length, List.length_append, ← hw.length_eq, hlen]
    refine ⟨ih hb, rfl, hq.lt hs, List.forall_mem_append.mpr ⟨bounds_list hw hi, ?_⟩⟩
    simp only [List.mem_singleton, forall_eq]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)

variable {G H : Type} [Group G] [Group H] {xs : List H} {ys : List G}

namespace Extension

private theorem len (h : Relations rs xs) : xs.length = rs.length := by
  induction rs generalizing xs with
  | nil => cases xs <;> first | rfl | contradiction
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs => exact congrArg Nat.succ (ih h.1)

private theorem mapped (π : G →* H) (ys : List G) (a : ℕ) :
    word (ys.map π) a = π (word ys a) := by
  induction ys generalizing a with
  | nil => exact (map_one _).symm
  | cons y ys ih =>
    rw [List.map_cons, word, word, ih]
    split <;> simp only [map_mul]

private theorem zero (ys : List G) : word ys 0 = 1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [word, ih]

/-- Wert eines Normalwortes mit gesetztem oder gelöschtem letzten Bit. -/
theorem append_word (ys : List G) (z : G) (a : ℕ) (ha : a < 2 ^ ys.length) :
    word (ys ++ [z]) a = word ys a ∧
      word (ys ++ [z]) (a + 2 ^ ys.length) = z * word ys a := by
  induction ys generalizing a with
  | nil =>
    have : a = 0 := by simpa using ha
    subst a
    simp [word]
  | cons y ys ih =>
    rw [List.length_cons, pow_succ] at ha
    have hl : a >>> 1 < 2 ^ ys.length := by rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
    obtain ⟨hlo, hhi⟩ := ih _ hl
    have hb : (a + 2 ^ (ys.length + 1)).testBit 0 = a.testBit 0 := by
      rw [Nat.testBit_zero, Nat.testBit_zero, pow_succ]
      rw [show (a + 2 ^ ys.length * 2) % 2 = a % 2 by omega]
    have he : (a + 2 ^ (ys.length + 1)) >>> 1 = (a >>> 1) + 2 ^ ys.length := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_one, pow_succ]
      omega
    rw [List.cons_append, List.length_cons, word, word, word, hb, he, hlo, hhi]
    cases a.testBit 0 <;> simp [mul_assoc]

theorem append_last (ys : List G) (z : G) : word (ys ++ [z]) (2 ^ ys.length) = z := by
  simpa only [zero_add, zero, mul_one] using (append_word ys z 0 (Nat.two_pow_pos _)).2

variable (π : G →* H) (z : G)
  (hk : ∀ u : G, π u = 1 ↔ u = 1 ∨ u = z)

include hk in
theorem lift_word (ys : List G) (a : ℕ) (ha : a < 2 ^ ys.length) (u : G)
    (hu : π u = word (ys.map π) a) :
    ∃ b, LiftWord ys.length a b ∧ u = word (ys ++ [z]) b := by
  rw [mapped] at hu
  have he : π (u * (word ys a)⁻¹) = 1 := by rw [map_mul, map_inv, hu, mul_inv_cancel]
  rcases (hk _).mp he with he | he
  · exact ⟨a, Or.inl rfl, (mul_inv_eq_one.mp he).trans (append_word ys z a ha).1.symm⟩
  · exact ⟨_, Or.inr rfl, (mul_inv_eq_iff_eq_mul.mp he).trans (append_word ys z a ha).2.symm⟩

include hk in
private theorem lift_list (ys : List G) (as : List ℕ) (ha : ∀ a ∈ as, a < 2 ^ ys.length)
    (us : List G) (hu : us.map π = as.map (word (ys.map π))) :
    ∃ bs, List.Forall₂ (LiftWord ys.length) as bs ∧ us = bs.map (word (ys ++ [z])) := by
  induction as generalizing us with
  | nil =>
    rw [List.map_nil, List.map_eq_nil_iff] at hu
    exact ⟨[], .nil, hu⟩
  | cons a as ih =>
    cases us with
    | nil => simp at hu
    | cons u us =>
      simp only [List.map_cons, List.cons.injEq] at hu
      rw [List.forall_mem_cons] at ha
      obtain ⟨b, hb, he⟩ := lift_word π z hk ys a ha.1 u hu.1
      obtain ⟨bs, hbs, hus⟩ := ih ha.2 us hu.2
      exact ⟨b :: bs, .cons hb hbs, by rw [List.map_cons, he, hus]⟩

include hk in
theorem kernel_card (hz : z ≠ 1) : Nat.card π.ker = 2 := by
  let t : π.ker := ⟨z, (hk z).mpr (Or.inr rfl)⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨1, t, fun he => hz (congrArg Subtype.val he.symm), ?_⟩
  ext u
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact ((hk _).mp u.property).imp Subtype.ext Subtype.ext

include hk in
theorem square (hz : z ≠ 1) : z ^ 2 = 1 := by
  have he : π (z ^ 2) = 1 := by rw [map_pow, (hk z).mpr (Or.inr rfl), one_pow]
  apply ((hk _).mp he).resolve_right
  intro h
  rw [sq] at h
  exact hz (mul_right_cancel (h.trans (one_mul z).symm))

include hk in
theorem lift_relations (hz : z ≠ 1) (hc : z ∈ Subgroup.center G) (hb : Bounded rs)
    (ys : List G) (hr : Relations rs (ys.map π)) :
    ∃ ss, LiftOf rs ss ∧ Relations ss (ys ++ [z]) := by
  induction rs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      refine ⟨_, .nil, ?_⟩
      simp only [List.nil_append, Relations, word, List.map_nil, square π z hk hz, and_self]
    | cons => contradiction
  | cons r rs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [List.map_cons, Relations] at hr
      obtain ⟨hr, hq, hi⟩ := hr
      obtain ⟨hb, _, hsq, him⟩ := hb
      obtain ⟨ss, hl, hr'⟩ := ih hb ys hr
      have he := len hr
      rw [List.length_map] at he
      rw [← he] at hsq him
      rw [← map_pow] at hq
      obtain ⟨b, hb', hbq⟩ := lift_word π z hk ys r.sq hsq (y ^ 2) hq
      have hmap : (ys.map fun x => y * x * y⁻¹).map π = r.images.map (word (ys.map π)) := by
        rw [← hi, List.map_map, List.map_map]
        simp only [Function.comp_def, map_mul, map_inv]
      obtain ⟨bs, hbs, him'⟩ := lift_list π z hk ys r.images him _ hmap
      let s : Row := ⟨b, bs ++ [2 ^ ys.length]⟩
      have hrow : LiftRow rs.length r s := by
        rw [← he]
        exact ⟨hb', bs, rfl, hbs⟩
      refine ⟨s :: ss, .cons hl hrow, ?_⟩
      rw [List.cons_append, Relations]
      refine ⟨hr', hbq, ?_⟩
      have hz' : y * z * y⁻¹ = z := (show Commute y z from Subgroup.mem_center_iff.mp hc _).mul_inv_cancel
      dsimp only [s]
      rw [List.map_append, List.map_append, him', List.map_singleton, List.map_singleton,
        append_last, hz']

include hk in
theorem lift_bijective (hz : z ≠ 1) (hp : Presents rs (ys.map π)) (hl : LiftOf rs ss) :
    Function.Bijective (fun n : Fin (2 ^ ss.length) => word (ys ++ [z]) n.val) := by
  have he := len hp.rels
  rw [List.length_map] at he
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨n, hn⟩ := hp.bij.2 x
    exact ⟨word ys n.val, (mapped _ _ _).symm.trans hn⟩
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro u
    obtain ⟨a, ha⟩ := hp.bij.2 (π u)
    obtain ⟨b, hb, hu⟩ := lift_word π z hk ys a.val (he.symm ▸ a.isLt) u ha.symm
    rw [he] at hb
    exact ⟨⟨b, hl.length.symm ▸ hb.lt a.isLt⟩, hu.symm⟩
  · have hH := Nat.card_congr (Equiv.ofBijective _ hp.bij)
    rw [Nat.card_fin] at hH
    rw [Nat.card_fin, hl.length, pow_succ, hH, ← Subgroup.card_ker_mul_card_range π,
      kernel_card π z hk hz, MonoidHom.range_eq_top.mpr hπ, Subgroup.card_top, Nat.mul_comm]

end Extension

/-- Vorgegebene Urbilder liefern eine Präsentation der zentralen Erweiterung.
Surjektivität folgt hier bereits aus der Liste von Urbildern. -/
theorem Presents.extend (hp : Presents rs xs) (hb : Bounded rs) (π : G →* H) (z : G)
    (hz : z ≠ 1) (hc : z ∈ Subgroup.center G)
    (hk : ∀ u : G, π u = 1 ↔ u = 1 ∨ u = z)
    (ys : List G) (hmap : ys.map π = xs) :
    ∃ ss, LiftOf rs ss ∧ Bounded ss ∧ Presents ss (ys ++ [z]) := by
  subst xs
  obtain ⟨ss, hl, hr⟩ := Extension.lift_relations π z hk hz hc hb ys hp.rels
  exact ⟨ss, hl, hl.bounded hb, hr, Extension.lift_bijective π z hk hz hp hl⟩

theorem Presents.exists_extension (hp : Presents rs xs) (hb : Bounded rs)
    (π : G →* H) (hπ : Function.Surjective π) (z : G) (hz : z ≠ 1)
    (hc : z ∈ Subgroup.center G) (hk : ∀ u : G, π u = 1 ↔ u = 1 ∨ u = z) :
    ∃ (ys : List G) (ss : Code), ys.map π = xs ∧ LiftOf rs ss ∧
      Bounded ss ∧ Presents ss (ys ++ [z]) := by
  let ys := xs.map (Function.surjInv hπ)
  have he : ys.map π = xs := by
    simp [ys, List.map_map, Function.comp_def, Function.surjInv_eq]
  obtain ⟨ss, hs⟩ := hp.extend hb π z hz hc hk ys he
  exact ⟨ys, ss, he, hs⟩

end Gruppen2048.PC
