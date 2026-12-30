module

public import Gruppen2048.CubicFoldCount

/-!
# Größe der Schichten mit genauem Erzeugnis

Bei `k = 0` hängt der Preis eines Tensors nicht vom Tensor ab. Der Beitrag
`exactSpan P L K 0` ist daher die Anzahl der Tensoren mit Erzeugnis `L`, mal
einer festen Zweierpotenz. Kürzt man diese Potenz in der Umkehrformel, so
erhält man eine Rekursion für die Größe der Schichten. Leere Schichten liefern
für jedes `k` den Beitrag null.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {d : ℕ} (P : First d) (L K : Submodule F (Target d))

/-! ### Der Beitrag bei `k = 0` -/

/-- Bei `k = 0` ist der Preis für alle Tensoren der Familie gleich. -/
theorem layerSize_price_zero (t : family P L) :
    price P L K 0 t =
      2 ^ Module.finrank F (Plane.planeRestrictions P K).dualAnnihilator := by
  simp only [price, total, ite_true]

/-- Bei `k = 0` ist der genaue Beitrag die Größe der Schicht, mal einer
Zweierpotenz, die nur von `K` abhängt. -/
theorem exactSpan_zero :
    exactSpan P L K 0 = Nat.card (Layer P L) *
      2 ^ Module.finrank F (Plane.planeRestrictions P K).dualAnnihilator := by
  letI : Fintype (Layer P L) := Fintype.ofFinite _
  rw [layers_exact_sum P L K 0]
  simp only [layerSize_price_zero, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Nat.card_eq_fintype_card]

/-! ### Rekursion für die Größe der Schichten -/

/-- Additive Form der Rekursion: Die Schichten der echten stabilen Unterräume
und die Schicht von `L` ergeben zusammen die ganze Familie. -/
theorem layer_card_add (hL : Stable (pullPair P) L)
    [Fintype (StrictUnder P L)] :
    (∑ J : StrictUnder P L, Nat.card (Layer P J.val)) + Nat.card (Layer P L) =
      2 ^ Module.finrank F (family P L) := by
  -- Der äußere Träger ist hier beliebig; wir wählen `L` selbst.
  have h := strict_add_exactSpan P L L hL 0
  simp only [exactSpan_zero] at h
  rw [below_zero, pow_add, ← Finset.sum_mul, ← add_mul] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h

/-- Die Größe der Schicht von `L` ist die Größe der Familie, vermindert um die
Größen der Schichten aller echten stabilen Unterräume. -/
theorem layer_card_sub (hL : Stable (pullPair P) L)
    [Fintype (StrictUnder P L)] :
    Nat.card (Layer P L) = 2 ^ Module.finrank F (family P L) -
      ∑ J : StrictUnder P L, Nat.card (Layer P J.val) := by
  rw [← layer_card_add P L hL, Nat.add_sub_cancel_left]

/-! ### Leere Schichten -/

/-- Eine leere Schicht liefert für jedes `k` den Beitrag null. -/
theorem exactSpan_of_empty (h : Nat.card (Layer P L) = 0) (k : ℕ) :
    exactSpan P L K k = 0 := by
  letI : Fintype (Layer P L) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at h
  have hE : IsEmpty (Layer P L) := Fintype.card_eq_zero_iff.mp h
  rw [layers_exact_sum P L K k]
  exact Finset.sum_eq_zero (fun t _ => (hE.false t).elim)

/-- Schöpfen die Schichten der echten stabilen Unterräume bereits die ganze
Familie aus, so verschwindet der Beitrag von `L` für jedes `k`. -/
theorem exactSpan_of_strict_full (hL : Stable (pullPair P) L)
    [Fintype (StrictUnder P L)]
    (h : ∑ J : StrictUnder P L, Nat.card (Layer P J.val) =
      2 ^ Module.finrank F (family P L)) (k : ℕ) :
    exactSpan P L K k = 0 := by
  have h0 : Nat.card (Layer P L) = 0 := by
    rw [layer_card_sub P L hL, h, Nat.sub_self]
  exact exactSpan_of_empty P L K h0 k

end Gruppen2048.Binary.Third.Pairing.Fold
