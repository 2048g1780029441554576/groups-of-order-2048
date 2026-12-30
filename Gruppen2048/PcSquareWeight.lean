module

public import Gruppen2048.PcSquareTransport
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Subperm

/-!
# Gewichte aus der Quadratabbildung

Aus der Faserzerlegung der Quadratabbildung auf den Quotientenkoordinaten
unterhalb von `2 ^ d` werden Farben, Gewichte und eine Signatur berechnet.
Ein `SquareTransport` permutiert die Koordinaten und ist mit dem
exklusiven Oder verträglich, daher erhält er alle diese Größen. Verschiedene
Signaturen schließen somit einen Transport aus.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ### Definitionen -/

/-- Indikator dafür, dass die Wörter `x` und `y` dasselbe Quadrat haben. -/
def sameSq (r : Code) (x y : ℕ) : ℕ := if mul r x x = mul r y y then 1 else 0

/-- Farbe von `x`: Größe der Quadratfaser, mit Markierung der Faser der Null. -/
def qColor (d : ℕ) (r : Code) (x : ℕ) : ℕ :=
  17 * sameSq r x 0 + ((List.range (2^d)).map (fun y => sameSq r x y)).sum

/-- Gewicht von `x`: Farbe von `x` zusammen mit der Korrelation der Farben
entlang der Verschiebung um `x`. -/
def qWeight (d : ℕ) (r : Code) (x : ℕ) : ℕ :=
  8191 * qColor d r x + ((List.range (2^d)).map (fun y =>
    qColor d r y * qColor d r (y ^^^ x) + sameSq r y (y ^^^ x))).sum

/-- Signatur: Summe der quadrierten Gewichte über alle Koordinaten. -/
def qSignature (d : ℕ) (r : Code) : ℕ :=
  ((List.range (2^d)).map (fun x => qWeight d r x ^ 2)).sum

/-! ### Umordnung von Summen -/

/-- Eine injektive lineare Abbildung permutiert die Bitwörter
unterhalb von `2 ^ d`. -/
theorem QuotLinear.map_range_perm {d : ℕ} {f : ℕ → ℕ} (h : QuotLinear d f) :
    List.Perm ((List.range (2 ^ d)).map f) (List.range (2 ^ d)) := by
  -- Die Bildliste ist duplikatfrei
  have hrange : (List.range (2 ^ d)).Nodup := by
    first
      | exact List.nodup_range
      | exact List.nodup_range _
  have hnodup : ((List.range (2 ^ d)).map f).Nodup :=
    List.Nodup.map_on
      (fun i hi j hj hij =>
        h.inj i (List.mem_range.mp hi) j (List.mem_range.mp hj) hij)
      hrange
  -- Alle Bilder liegen wieder unterhalb der Schranke
  have hsub : (List.range (2 ^ d)).map f ⊆ List.range (2 ^ d) := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (h.bound i (List.mem_range.mp hi))
  -- Beide Listen sind gleich lang
  have hlen : (List.range (2 ^ d)).length ≤ ((List.range (2 ^ d)).map f).length := by
    simp
  exact (List.subperm_of_subset hnodup hsub).perm_of_length_le hlen

/-- Stimmt `g` nach Vorschalten von `f` mit `k` überein, so sind die Summen von
`g` und `k` über alle Koordinaten gleich. -/
theorem QuotLinear.sum_congr {d : ℕ} {f : ℕ → ℕ} (h : QuotLinear d f) {g k : ℕ → ℕ}
    (hg : ∀ y < 2 ^ d, g (f y) = k y) :
    ((List.range (2 ^ d)).map g).sum = ((List.range (2 ^ d)).map k).sum := by
  have hperm : (((List.range (2 ^ d)).map f).map g).sum
      = ((List.range (2 ^ d)).map g).sum := by
    first
      | exact (h.map_range_perm.map g).sum_eq
      | exact (h.map_range_perm.map g).sum_nat
  have hmap : ((List.range (2 ^ d)).map f).map g = (List.range (2 ^ d)).map k := by
    rw [List.map_map]
    exact List.map_congr_left (fun y hy => hg y (List.mem_range.mp hy))
  rw [← hperm, hmap]

/-! ### Invarianz unter Transport -/

/-- Der Transport erhält den Indikator gleicher Quadrate. -/
theorem SquareTransport.sameSq_eq {d : ℕ} {r s : Code} {f : ℕ → ℕ}
    (h : SquareTransport d r s f) {x y : ℕ} (hx : x < 2 ^ d) (hy : y < 2 ^ d) :
    sameSq r (f x) (f y) = sameSq s x y := by
  unfold sameSq
  by_cases hs : mul s x x = mul s y y
  · rw [if_pos hs, if_pos ((h.sq x hx y hy).mpr hs)]
  · rw [if_neg hs, if_neg (fun hr => hs ((h.sq x hx y hy).mp hr))]

/-- Der Transport erhält die Farben. -/
theorem SquareTransport.color {d : ℕ} {r s : Code} {f : ℕ → ℕ}
    (h : SquareTransport d r s f) {x : ℕ} (hx : x < 2 ^ d) :
    qColor d r (f x) = qColor d s x := by
  -- Vergleich mit dem Nullwort, das unter `f` fest bleibt
  have h0 : sameSq r (f x) 0 = sameSq s x 0 := by
    have h1 := h.sameSq_eq hx (Nat.two_pow_pos d)
    rwa [h.zero] at h1
  -- Vergleich der Fasergrößen
  have hs : ((List.range (2 ^ d)).map (fun y => sameSq r (f x) y)).sum
      = ((List.range (2 ^ d)).map (fun y => sameSq s x y)).sum :=
    h.toQuotLinear.sum_congr (fun y hy => h.sameSq_eq hx hy)
  unfold qColor
  rw [h0, hs]

/-- Der Transport erhält die Gewichte. -/
theorem SquareTransport.weight {d : ℕ} {r s : Code} {f : ℕ → ℕ}
    (h : SquareTransport d r s f) (i : ℕ) (hi : i < 2 ^ d) :
    qWeight d r (f i) = qWeight d s i := by
  have hc : qColor d r (f i) = qColor d s i := h.color hi
  have hs : ((List.range (2 ^ d)).map (fun y =>
        qColor d r y * qColor d r (y ^^^ f i) + sameSq r y (y ^^^ f i))).sum
      = ((List.range (2 ^ d)).map (fun y =>
        qColor d s y * qColor d s (y ^^^ i) + sameSq s y (y ^^^ i))).sum := by
    apply h.toQuotLinear.sum_congr
    intro y hy
    have hxy : y ^^^ i < 2 ^ d := Nat.xor_lt_two_pow hy hi
    -- Additivität von `f` bezüglich des exklusiven Oders
    have ha : f y ^^^ f i = f (y ^^^ i) := (h.add y hy i hi).symm
    show qColor d r (f y) * qColor d r (f y ^^^ f i) + sameSq r (f y) (f y ^^^ f i)
      = qColor d s y * qColor d s (y ^^^ i) + sameSq s y (y ^^^ i)
    rw [ha, h.color hy, h.color hxy, h.sameSq_eq hy hxy]
  unfold qWeight
  rw [hc, hs]

/-- Der Transport erhält die Signatur. -/
theorem SquareTransport.signature {d : ℕ} {r s : Code} {f : ℕ → ℕ}
    (h : SquareTransport d r s f) :
    qSignature d r = qSignature d s := by
  unfold qSignature
  apply h.toQuotLinear.sum_congr
  intro y hy
  show qWeight d r (f y) ^ 2 = qWeight d s y ^ 2
  rw [h.weight y hy]

/-- Bei verschiedenen Signaturen gibt es keinen Transport. -/
theorem not_squareTransport_of_signature_ne {d : ℕ} {r s : Code}
    (hne : qSignature d r ≠ qSignature d s) :
    ¬ ∃ f : ℕ → ℕ, SquareTransport d r s f := by
  rintro ⟨f, h⟩
  exact hne h.signature

end Gruppen2048.PC
