module

public import Gruppen2048.LastPair

/-!
# Bei zweidimensionaler zweiter Schicht hat die dritte Dimension höchstens drei

Wir rechnen zunächst modulo P₃ und teilen dann die Quadrate von P₁ heraus.
Deren Bild hat höchstens vier Elemente. In der verbleibenden Gruppe ist
P₁ elementarabelsch, und [x²,y] = [[x,y],x]. Ist ein solcher Kommutator
ungleich 1, so erzeugen x² und [x,y] die Gruppe P₁ modulo P₂.

Die Bilder von [−,x] und [−,y] auf P₁ liegen dann beide in der von [x²,y]
erzeugten Geraden. Das gilt auch für Produkte und Inverse von x und y.
Mit der Darstellung von [x,y] als Produkt dreier Quadrate folgt dieselbe
Einschränkung für alle Kommutatoren von P₁ mit G.
-/

@[expose] public section

namespace Gruppen2048
namespace SmallSecond

open scoped commutatorElement
open LastPair

variable {G : Type} [Group G]

private def Q (x : G) : series G 1 := ⟨x ^ 2, pow_mem_series x 1⟩

private def C (x y : G) : series G 1 :=
  ⟨⁅x,y⁆, Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator
    (Subgroup.mem_top x) (Subgroup.mem_top y))⟩

private theorem comm_symm (hs : ∀ a ∈ series G 1, a ^ 2 = 1) (x y : G) :
    ⁅x, y⁆ = ⁅y, x⁆ := by
  rw [← commutatorElement_inv x y]
  exact eq_inv_iff_mul_eq_one.mpr (by rw [← sq]; exact hs _ (C x y).property)

private theorem comm_sq (hs : ∀ a ∈ series G 1, a ^ 2 = 1) (x y : G) :
    ⁅x ^ 2, y⁆ = ⁅⁅x, y⁆, x⁆ := by
  have he : ⁅x, y⁆⁻¹ = ⁅x, y⁆ := inv_eq_iff_mul_eq_one.mpr
    (by rw [← sq]; exact hs _ (C x y).property)
  rw [sq x, commutatorElement_mul_left_eq_conj_mul, comm_symm hs ⁅x,y⁆ x,
    commutatorElement_def x ⁅x,y⁆, he]

private theorem comm_as_squares (x y : G) :
    C x y = Q x * Q (x⁻¹ * y) * Q y⁻¹ := by
  apply Subtype.ext
  change ⁅x, y⁆ = x ^ 2 * (x⁻¹ * y) ^ 2 * (y⁻¹) ^ 2
  simp [commutatorElement_def, sq, mul_assoc]

private theorem strict_double {U V : Subgroup G} [Finite G] (hu : U < V) :
    Nat.card U * 2 ≤ Nat.card V := by
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hu.le
  have hc := Subgroup.card_lt_of_lt hu
  have hk2 : 2 ≤ k := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (Nat.card U) (by omega : k ≤ 1)
    rw [← hk, mul_one] at hh
    omega
  rw [hk]
  exact Nat.mul_le_mul_left _ hk2

variable [Finite G] {x y : G}

/-- x² liegt außerhalb P₂, aber im Kern von [−,x]. Der Kommutator
[x,y] liegt sogar außerhalb dieses Kerns. Zwei echte Zwischenschritte
reichen aus, weil P₂ in P₁ den Index vier hat. -/
private theorem span_pair (hend : series G 3 = ⊥)
    (hs : ∀ a ∈ series G 1, a ^ 2 = 1)
    (he : Nat.card (series G 1) = Nat.card (series G 2) * 4)
    (hne : ⁅x ^ 2, y⁆ ≠ 1) (M : Subgroup (series G 1))
    (hm : ∀ u : series G 1, u.val ∈ series G 2 → u ∈ M)
    (ha : Q x ∈ M) (hb : C x y ∈ M) : M = ⊤ := by
  let U := (series G 2).subgroupOf (series G 1)
  let V := M ⊓ (bracketLeft (i := 1) hend x).ker
  have hUV : U < V := by
    apply lt_of_le_not_ge
    · exact fun u hu => ⟨hm u hu, bracket_trivial hend x u hu⟩
    · intro h
      have hq : Q x ∈ V := ⟨ha, ((Commute.refl x).pow_left 2).commutator_eq⟩
      exact hne (bracket_trivial hend y (Q x) (h hq))
  have hVM : V < M := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    apply hne
    rw [comm_sq hs]
    exact (h hb).2
  have hu : Nat.card U = Nat.card (series G 2) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (series_antitone (G := G) (by decide : 1 ≤ 2))).toEquiv
  apply M.eq_top_of_le_card
  have h1 := strict_double hUV
  have h2 := strict_double hVM
  omega

/-- Sind die Bilder von [−,x] und [−,y] kontrolliert, so gilt das auch
für [−,x⁻¹y]. Die drei Quadrate in [x,y] liegen damit in derselben
Schranke wie x² selbst. -/
private theorem line (hend : series G 3 = ⊥)
    (hs : ∀ a ∈ series G 1, a ^ 2 = 1)
    (he : Nat.card (series G 1) = Nat.card (series G 2) * 4)
    (hne : ⁅x ^ 2, y⁆ ≠ 1) :
    series G 2 ≤ Subgroup.zpowers ⁅x ^ 2, y⁆ := by
  let N := Subgroup.zpowers ⁅x ^ 2, y⁆
  have ht : ⁅x ^ 2, y⁆ ∈ N := Subgroup.mem_zpowers _
  have check (w : G) (ha : ⁅x ^ 2, w⁆ ∈ N) (hb : ⁅⁅x,y⁆, w⁆ ∈ N) (u : series G 1) :
      ⁅u.val, w⁆ ∈ N := by
    have htop := span_pair hend hs he hne (N.comap (bracketLeft (i := 1) hend w))
      (fun a h => by rw [Subgroup.mem_comap, bracket_trivial hend w a h]; exact N.one_mem) ha hb
    exact (Subgroup.eq_top_iff' _).mp htop u
  have hx : ∀ a : series G 1, ⁅a.val, x⁆ ∈ N := by
    apply check
    · rw [((Commute.refl x).pow_left 2).commutator_eq]
      exact N.one_mem
    · rwa [← comm_sq hs]
  have hy : ∀ a : series G 1, ⁅a.val, y⁆ ∈ N := by
    apply check _ ht
    rw [comm_symm hs x y, ← comm_sq hs]
    exact hx (Q y)
  have hq (w : G) (hw : ∀ a : series G 1, ⁅a.val, w⁆ ∈ N) (v : G) : ⁅w ^ 2,v⁆ ∈ N := by
    rw [comm_sq hs]
    exact hw (C w v)
  have hxy (a : series G 1) : ⁅a.val, x⁻¹ * y⁆ ∈ N := by
    change bracketRight (i := 1) hend a (x⁻¹ * y) ∈ N
    rw [map_mul, map_inv]
    exact N.mul_mem (N.inv_mem (hx a)) (hy a)
  have hy' (a : series G 1) : ⁅a.val, y⁻¹⁆ ∈ N := by
    change bracketRight (i := 1) hend a y⁻¹ ∈ N
    rw [map_inv]
    exact N.inv_mem (hy a)
  apply (generated (i := 1) N).mpr
  refine ⟨fun u => by rw [hs _ u.property]; exact N.one_mem, ?_⟩
  intro u w
  apply check w (hq x hx w) _ u
  change bracketLeft (i := 1) hend w (C x y) ∈ N
  rw [comm_as_squares, map_mul, map_mul]
  exact N.mul_mem (N.mul_mem (hq x hx w) (hq _ hxy w)) (hq _ hy' w)

/-- Wenn die Quadrate von P₁ verschwinden, bleibt höchstens eine Dimension. -/
theorem elementary_bound (hend : series G 3 = ⊥)
    (hs : ∀ a ∈ series G 1, a ^ 2 = 1)
    (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) :
    Nat.card (series G 2) ≤ 2 := by
  by_cases hn : ∀ x y : G, ⁅x ^ 2, y⁆ = 1
  · have hc : series G 1 ≤ Subgroup.center G := by
      rw [series_one_eq]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x, rfl⟩
      exact Subgroup.mem_center_iff.mpr fun y =>
        (commutatorElement_eq_one_iff_mul_comm.mp (hn x y)).symm
    rw [(series_succ_eq_bot_iff 1).mpr ⟨hs, hc⟩, Subgroup.card_bot]
    decide
  · push Not at hn
    obtain ⟨x, y, hxy⟩ := hn
    refine (Subgroup.card_le_of_le (line hend hs he hxy)).trans ?_
    rw [Nat.card_zpowers]
    exact orderOf_le_of_pow_eq_one (by decide : 0 < 2) (hs _ (C (x^2) y).property)

/-- Das Bild der Quadratabbildung auf P₁ hat höchstens vier Elemente.
Teilen durch dieses Bild ändert den Index von P₂ in P₁ nicht. -/
theorem third_card (hend : series G 3 = ⊥)
    (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) :
    Nat.card (series G 2) ≤ 8 := by
  let S := (squareHom (i := 1) hend le_rfl).range
  have h21 : series G 2 ≤ series G 1 := series_antitone (by decide : 1 ≤ 2)
  have hc : Nat.card S ≤ 4 :=
    image_bound h21 he _ (square_trivial (i := 1) hend le_rfl)
  have hS : S ≤ series G 2 := by
    rintro _ ⟨u, rfl⟩
    exact (generated (i := 1) (series G 2)).mp le_rfl |>.1 u
  let : S.Normal := Subgroup.normal_of_le_center (hS.trans ((series_succ_eq_bot_iff 2).mp hend).2)
  have hq : series (G ⧸ S) 3 = ⊥ := by
    rw [series_quotient_eq_bot_iff, hend]
    exact bot_le
  have hs : ∀ u ∈ series (G ⧸ S) 1, u ^ 2 = 1 := by
    rw [← series_map (QuotientGroup.mk' S) (QuotientGroup.mk'_surjective S)]
    rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨⟨x, hx⟩, rfl⟩
  have hi : Nat.card (series (G ⧸ S) 1) = Nat.card (series (G ⧸ S) 2) * 4 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := S))
    rw [series_quotient_card_mul (hS.trans h21), Nat.mul_right_comm, series_quotient_card_mul hS, he]
  rw [← series_quotient_card_mul hS]
  exact Nat.mul_le_mul (elementary_bound hq hs hi) hc

end SmallSecond

/-- Ist die zweite Schicht zweidimensional, so hat die dritte Schicht
Dimension höchstens drei. -/
theorem small_second_bound (t : T) (h : layer t 1 = 2) : layer t 2 ≤ 3 := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  change layer (isoType a) 1 = 2 at h
  let R := Carrier a ⧸ series (Carrier a) 3
  have hend : series R 3 = ⊥ := (series_quotient_eq_bot_iff _ _).mpr le_rfl
  have he := LastPair.quotient_layer a (j := 1) (n := 3) (by decide)
  rw [h] at he
  have hl := LastPair.quotient_layer a (j := 2) (n := 3) le_rfl
  rw [hend, Subgroup.card_bot, one_mul] at hl
  have hb : Nat.card (series R 2) ≤ 2 ^ 3 := SmallSecond.third_card hend he
  rw [hl] at hb
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb

end Gruppen2048
