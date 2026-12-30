module

public import Gruppen2048.LastPair

/-!
# Die dritte Schicht bei zwei Erzeugern

In der Gruppe modulo P₃ seien x und y Erzeuger modulo P₁ und c = [x,y].
Alle Kommutatoren liegen modulo P₂ in der von c erzeugten Gruppe.
Damit wird P₁ modulo P₂ von x², y² und c erzeugt. Die Quadrate aus P₁
werden folglich von x⁴, y⁴ und c² erzeugt. Die verbleibenden Beiträge zu
P₂ liegen im Bild von [c,−], das höchstens vier Elemente enthält.
-/

@[expose] public section

namespace Gruppen2048
namespace TwoGenerator

open scoped commutatorElement
open LastPair

variable {G : Type} [Group G] {x y : G}

def Generates (x y : G) : Prop :=
  series G 1 ⊔ Subgroup.zpowers x ⊔ Subgroup.zpowers y = ⊤

theorem exists_pair [Finite G] (hd : Nat.card G ≤ Nat.card (series G 1) * 4) :
    ∃ x y : G, Generates x y := by
  obtain ⟨x, hx⟩ := add_generator (series G 1) 1 hd
  obtain ⟨y, hy⟩ := add_generator _ 0 hx
  rw [pow_zero, mul_one] at hy
  exact ⟨x, y, Subgroup.eq_top_of_le_card _ hy⟩

private theorem all_mem (h : Generates x y) (N : Subgroup G)
    (hp : series G 1 ≤ N) (hx : x ∈ N) (hy : y ∈ N) : ∀ a : G, a ∈ N := by
  have he : series G 1 ⊔ Subgroup.zpowers x ⊔ Subgroup.zpowers y ≤ N :=
    sup_le (sup_le hp (Subgroup.zpowers_le.mpr hx)) (Subgroup.zpowers_le.mpr hy)
  rw [show _ = ⊤ from h] at he
  exact fun a => he (Subgroup.mem_top a)

private def Q (x : G) : series G 1 := ⟨x ^ 2, pow_mem_series x 1⟩

private def C (x y : G) : series G 1 :=
  ⟨⁅x,y⁆, Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator
    (Subgroup.mem_top x) (Subgroup.mem_top y))⟩

private theorem normal_between {N : Subgroup G} (h1 : N ≤ series G 1)
    (h2 : series G 2 ≤ N) : N.Normal := by
  constructor
  intro u hu v
  change MulAut.conj v u ∈ N
  rw [conj_eq_commutatorElement_mul, ← commutatorElement_inv u v]
  exact N.mul_mem (N.inv_mem (h2 (bracket_mem (i := 1) ⟨u, h1 hu⟩ v))) hu

/-- Urbild des Zentralisators eines Elements modulo N. -/
private def relative (N : Subgroup G) [N.Normal] (a : G) : Subgroup G :=
  (Subgroup.centralizer {QuotientGroup.mk' N a}).comap (QuotientGroup.mk' N)

private theorem mem_relative {N : Subgroup G} [N.Normal] {a b : G} :
    b ∈ relative N a ↔ ⁅b,a⁆ ∈ N := by
  rw [relative, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff,
    ← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
  exact QuotientGroup.eq_one_iff _

/-- Enthält N das Glied P₂ und den Kommutator der beiden Erzeuger, dann
ist der Quotient abelsch. -/
theorem all_comm (h : Generates x y) {N : Subgroup G} [N.Normal]
    (hp : series G 2 ≤ N) (hc : ⁅x, y⁆ ∈ N) (a b : G) : ⁅a, b⁆ ∈ N := by
  have aux (w : G) (hx : ⁅x,w⁆ ∈ N) (hy : ⁅y,w⁆ ∈ N) (v : G) : ⁅v,w⁆ ∈ N := by
    have hu : series G 1 ≤ relative N w :=
      fun u hu => mem_relative.mpr (hp (bracket_mem (i := 1) ⟨u, hu⟩ w))
    exact mem_relative.mp (all_mem h _ hu (mem_relative.mpr hx) (mem_relative.mpr hy) v)
  have hx := aux x (by rw [commutatorElement_self]; exact N.one_mem)
    (by rw [← commutatorElement_inv x y]; exact N.inv_mem hc) b
  have hy := aux y hc (by rw [commutatorElement_self]; exact N.one_mem) b
  apply aux b _ _ a
  · rw [← commutatorElement_inv b x]
    exact N.inv_mem hx
  · rw [← commutatorElement_inv b y]
    exact N.inv_mem hy

/-- Das Erzeugnis der Quadrate aus G lässt sich modulo P₂ mit drei
Elementen beschreiben. -/
theorem spans_first (h : Generates x y) {N : Subgroup G}
    (h1 : N ≤ series G 1) (h2 : series G 2 ≤ N)
    (hx : x ^ 2 ∈ N) (hy : y ^ 2 ∈ N) (hc : ⁅x,y⁆ ∈ N) : series G 1 ≤ N := by
  let : N.Normal := normal_between h1 h2
  let π := QuotientGroup.mk' N
  have hcomm (a b : G) : Commute (π a) (π b) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (all_comm h h2 hc a b)
  let f : G →* G ⧸ N := {
    toFun := fun a => π a ^ 2
    map_one' := by rw [map_one, one_pow]
    map_mul' := fun a b => by rw [map_mul, (hcomm a b).mul_pow]
  }
  have hk (a : G) : a ∈ f.ker ↔ a ^ 2 ∈ N := by
    change π a ^ 2 = 1 ↔ _
    rw [← map_pow]
    exact QuotientGroup.eq_one_iff _
  have hom : series G 1 ≤ f.ker := by
    intro a ha
    exact (hk a).mpr (h2 ((generated (i := 1) _).mp le_rfl |>.1 ⟨a, ha⟩))
  rw [series_one_eq]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨a, rfl⟩
  exact (hk a).mp (all_mem h _ hom ((hk x).mpr hx) ((hk y).mpr hy) a)

/-- Die zentrale Abbildung u ↦ u² auf P₁ ist damit auf diesen drei
Erzeugern festgelegt. -/
theorem squares (hend : series G 3 = ⊥) (h : Generates x y)
    (S : Subgroup G) (hx : (x ^ 2) ^ 2 ∈ S) (hy : (y ^ 2) ^ 2 ∈ S)
    (hc : ⁅x,y⁆ ^ 2 ∈ S) (u : series G 1) : u.val ^ 2 ∈ S := by
  let U := S.comap (squareHom (i := 1) hend le_rfl)
  let N := U.map (series G 1).subtype
  have h2 : series G 2 ≤ N := by
    intro a ha
    let w : series G 1 := ⟨a, series_antitone (by decide : 1 ≤ 2) ha⟩
    refine ⟨w, ?_, rfl⟩
    change squareHom (i := 1) hend le_rfl w ∈ S
    rw [square_trivial _ _ w ha]
    exact S.one_mem
  have h1 : series G 1 ≤ N := spans_first h (Subgroup.map_subtype_le U) h2
    ⟨Q x, hx, rfl⟩ ⟨Q y, hy, rfl⟩ ⟨C x y, hc, rfl⟩
  obtain ⟨w, hw, he⟩ := h1 u.property
  have hu : w = u := Subtype.ext he
  subst w
  exact hw

/-- Außer den Quadraten aus P₁ genügt das Bild von [c,−] für das gesamte
Glied P₂. -/
theorem spans_second (hend : series G 3 = ⊥) (h : Generates x y)
    (N : Subgroup G) [N.Normal] (hs : ∀ u : series G 1, u.val ^ 2 ∈ N)
    (hc : ∀ a : G, ⁅⁅x,y⁆,a⁆ ∈ N) : series G 2 ≤ N := by
  let J := Subgroup.zpowers ⁅x,y⁆ ⊔ series G 2
  have hj : J ≤ series G 1 :=
    sup_le (Subgroup.zpowers_le.mpr (C x y).property) (series_antitone (by decide : 1 ≤ 2))
  have h2 : series G 2 ≤ J := le_sup_right
  let : J.Normal := normal_between hj h2
  have hjc : ⁅x,y⁆ ∈ J := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have hu (w : G) : J ≤ relative N w := by
    refine sup_le (Subgroup.zpowers_le.mpr (mem_relative.mpr (hc w))) ?_
    intro z hz
    have hz' := ((series_succ_eq_bot_iff 2).mp hend).2 hz
    apply mem_relative.mpr
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz' w).symm]
    exact N.one_mem
  apply (generated (i := 1) N).mpr
  refine ⟨hs, fun u v => mem_relative.mp ?_⟩
  suffices series G 1 ≤ relative N v from this u.property
  rw [series_one_eq]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨a, rfl⟩
  apply mem_relative.mpr
  have ht := mem_relative.mp (hu a (all_comm h h2 hjc a v))
  have he : ⁅a ^ 2,v⁆ = ⁅⁅a,v⁆,a⁆⁻¹ * ⁅a,v⁆ ^ 2 := by
    rw [commutatorElement_inv, sq a, commutatorElement_mul_left_eq_conj_mul,
      commutatorElement_def a ⁅a,v⁆, sq ⁅a,v⁆, mul_assoc _ ⁅a,v⁆⁻¹, inv_mul_cancel_left]
  rw [he]
  exact N.mul_mem (N.inv_mem ht) (hs (C a v))

private theorem square_line (hend : series G 3 = ⊥) (a : series G 1) :
    Subgroup.zpowers (a.val ^ 2) ≤ Subgroup.center G ∧
      Nat.card (Subgroup.zpowers (a.val ^ 2)) ≤ 2 := by
  have ha := ((generated (i := 1) (series G 2)).mp le_rfl).1 a
  obtain ⟨hs, hc⟩ := (series_succ_eq_bot_iff 2).mp hend
  refine ⟨Subgroup.zpowers_le.mpr (hc ha), ?_⟩
  rw [Nat.card_zpowers]
  exact orderOf_le_of_pow_eq_one (by decide : 0 < 2) (hs _ ha)

variable [Finite G]

/-- Für zwei Erzeuger hat das letzte Glied bei P₃ = 1 höchstens 32
Elemente. Die Rechnung verwendet keine Vorgabe für die Gesamtordnung. -/
theorem third_card (hend : series G 3 = ⊥)
    (hd : Nat.card G ≤ Nat.card (series G 1) * 4) :
    Nat.card (series G 2) ≤ 32 := by
  obtain ⟨x, y, h⟩ := exists_pair hd
  let X := Subgroup.zpowers ((x ^ 2) ^ 2)
  let Y := Subgroup.zpowers ((y ^ 2) ^ 2)
  let Z := Subgroup.zpowers (⁅x,y⁆ ^ 2)
  let S := X ⊔ Y ⊔ Z
  let f := bracketRight (i := 1) hend (C x y)
  obtain ⟨hx, hx2⟩ := square_line hend (Q x)
  obtain ⟨hy, hy2⟩ := square_line hend (Q y)
  obtain ⟨hz, hz2⟩ := square_line hend (C x y)
  let : Y.Normal := Subgroup.normal_of_le_center hy
  let : Z.Normal := Subgroup.normal_of_le_center hz
  let : S.Normal := Subgroup.normal_of_le_center (sup_le (sup_le hx hy) hz)
  have hs : Nat.card S ≤ 8 :=
    (join_bound (X ⊔ Y) Z).trans (Nat.mul_le_mul
      ((join_bound X Y).trans (Nat.mul_le_mul hx2 hy2)) hz2)
  have hf : Nat.card f.range ≤ 4 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := series G 1))
    have hker : series G 1 ≤ f.ker := first_le_ker hend (C x y)
    exact (Nat.mul_le_mul_right _ (Subgroup.card_le_of_le hker)).trans
      ((Subgroup.card_ker_mul_card_range f).le.trans hd)
  have hc : f.range ≤ Subgroup.center G := by
    rintro _ ⟨a, rfl⟩
    exact ((series_succ_eq_bot_iff 2).mp hend).2 (bracket_mem (C x y) a)
  let : f.range.Normal := Subgroup.normal_of_le_center hc
  have hs' : ∀ u : series G 1, u.val ^ 2 ∈ S :=
    squares hend h S
      (Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)))
      (Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  have hle : series G 2 ≤ S ⊔ f.range :=
    spans_second hend h _ (fun u => Subgroup.mem_sup_left (hs' u))
      (fun a => Subgroup.mem_sup_right (show ⁅⁅x,y⁆,a⁆ ∈ f.range from ⟨a,rfl⟩))
  exact (Subgroup.card_le_of_le hle).trans
    ((join_bound S f.range).trans (Nat.mul_le_mul hs hf))

end TwoGenerator

/-- Bei Erzeugerrang zwei hat die dritte Schicht Dimension höchstens fünf. -/
theorem rank_two_third (t : T) (h : layer t 0 = 2) : layer t 2 ≤ 5 := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  change layer (isoType a) 0 = 2 at h
  let R := Carrier a ⧸ series (Carrier a) 3
  have hend : series R 3 = ⊥ := (series_quotient_eq_bot_iff _ _).mpr le_rfl
  have hd := LastPair.quotient_layer a (j := 0) (n := 3) (by decide)
  rw [series_zero, Subgroup.card_top, h] at hd
  have hl := LastPair.quotient_layer a (j := 2) (n := 3) le_rfl
  rw [hend, Subgroup.card_bot, one_mul] at hl
  have hb : Nat.card (series R 2) ≤ 2 ^ 5 := TwoGenerator.third_card hend hd.le
  rw [hl] at hb
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb

end Gruppen2048
