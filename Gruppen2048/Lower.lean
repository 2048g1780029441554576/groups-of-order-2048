module

public import Gruppen2048.Frame
public import Gruppen2048.Span
public import Gruppen2048.Twist
public import Gruppen2048.Census

/-!
Eine von den Zähltabellen unabhängige untere Schranke aus Gruppen der Klasse 2.
Die Gruppe zu einer Koeffizientenmatrix wird auf einer festen Menge dargestellt.
Jeder Isomorphismus liefert zwei lineare Basiswechsel. Aus diesen lässt sich
die Zielmatrix bei gegebener Ausgangsmatrix eindeutig rekonstruieren.
-/
@[expose] public section

namespace Gruppen2048
noncomputable section
namespace Binary

variable {d k : ℕ}

theorem twist_profile (s : Family d k) (h : d + k = 11) (hk : 0 < k)
    (a : Law 2048) (e : Carrier a ≃* Twist s) : profile (isoType a) = [d, k] := by
  have hw : weight (isoType a) 1 = k := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    change 2 ^ weight (isoType a) 1 = 2 ^ k
    rw [← order_series, ← Subgroup.card_map_of_injective (K := series (Carrier a) 1)
      (f := e.toMonoidHom) e.injective, series_iso, twist_first _ (quad_span s)]
  have he : weight (isoType a) 2 = 0 := by
    rw [weight_zero_iff, ← Subgroup.map_eq_bot_iff_of_injective (f := e.toMonoidHom) _ e.injective,
      series_iso, twist_second]
  have hc : height (isoType a) = 2 := by
    have hu := (height_le_iff _ _).mpr he
    have hl := mt (height_le_iff (isoType a) 1).mp (by omega)
    omega
  rw [profile, hc, show List.range 2 = [0, 1] from rfl]
  change [weight (isoType a) 0 - weight (isoType a) 1,
    weight (isoType a) 1 - weight (isoType a) 2] = [d, k]
  rw [hw, he, weight_start, Nat.sub_zero, ← h, Nat.add_sub_cancel]

theorem profile_inequality (h : d + k = 11) (hk : 0 < k) (hd : k ≤ Fintype.card (Pair d)) :
    frames (Fintype.card (Pair d)) k ≤ profileCount [d,k] * (frames k k * frames d d) := by
  have existsLaw (s : Family d k) : ∃ a : Law 2048, Nonempty (Carrier a ≃* Twist s) := by
    apply represented
    rw [twist_card, h]
    decide
  choose law iso using existsLaw
  let f : Family d k → {t : T // profile t = [d,k]} :=
    fun s => ⟨isoType (law s), twist_profile s h hk _ (iso s).some⟩
  apply parameter_bound f hd quad_injective
  intro s t he
  obtain ⟨e⟩ := (isoType_eq_iff (law s) (law t)).mp (congrArg Subtype.val he)
  exact twist_iso (quad_span s) (quad_span t)
    (((iso s).some.symm.trans e).trans (iso t).some)

theorem profile_bound {m n : ℕ} (h : d + k = 11) (hk : 0 < k)
    (hc : Fintype.card (Pair d) = n) (hd : k ≤ n)
    (hn : (m - 1) * (frames k k * frames d d) < frames n k) : m ≤ profileCount [d,k] := by
  have hi := profile_inequality h hk (hd.trans_eq hc.symm)
  rw [hc] at hi
  have hl := Nat.lt_of_mul_lt_mul_right (hn.trans_le hi)
  omega

end Binary

/-- Verschiedene Profile gleicher Länge dürfen ohne weitere Annahmen addiert werden. -/
theorem selected_profiles_le {c : ℕ} (l : List Shape)
    (hn : l.Nodup) (hl : ∀ p ∈ l, p.length = c) :
    (l.map profileCount).sum ≤ classCount c := by
  classical
  let := Fintype.ofFinite T
  rw [← List.sum_toFinset _ hn]
  unfold profileCount
  simp only [classCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨ht, (profile_length t).symm.trans
    (hl _ (List.mem_toFinset.mp hp))⟩

open Binary in
theorem lower_class_two : 1773495872887971 ≤ classCount 2 := by
  have b4 : 315 ≤ profileCount [4,7] :=
    profile_bound (n := 10) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b5 : 6129561679 ≤ profileCount [5,6] :=
    profile_bound (n := 15) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b6 : 201237164194238 ≤ profileCount [6,5] :=
    profile_bound (n := 21) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b7 : 1571891390832153 ≤ profileCount [7,4] :=
    profile_bound (n := 28) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b8 : 361188299290 ≤ profileCount [8,3] :=
    profile_bound (n := 36) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b9 : 295 ≤ profileCount [9,2] :=
    profile_bound (n := 45) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b10 : 1 ≤ profileCount [10,1] :=
    profile_bound (n := 55) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ht := selected_profiles_le (c := 2)
    [[4,7],[5,6],[6,5],[7,4],[8,3],[9,2],[10,1]] (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ht
  omega

end
end Gruppen2048
