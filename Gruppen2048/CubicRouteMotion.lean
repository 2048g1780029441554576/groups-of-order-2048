module

public import Gruppen2048.CubicRoutes

/-!
# Bewegung von Einträgen entlang einer Route

Eine Route wirkt auf den Kennzahlen der Linearformen wie der Rückzug unter
einem Basiswechsel Q aus dem Zentralisator von P. Zulässige Endpunkte einer
Route sind Kennzahlpaare von Schlüsseln, und Q führt den einen Schlüssel in
den anderen über. Deshalb stimmen die zugehörigen Einträge überein.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Route

variable {d m k : ℕ} {P Q : First d} {gs : List ℕ} {ps : Places}
  {moves : List Move}

/-- Die Prüfung der Zulässigkeit zerfällt in zwei Schranken und den Test
des Paares. -/
theorem admissible_split {p : Point} (h : admissible d gs p = true) :
    p.1 < 2^d ∧ p.2 < 2^d ∧ validPair gs p.1 p.2 = true := by
  unfold admissible at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, h3⟩

/-- Die Prüfung einer Verbindung liefert die Gleichungen der Endpunkte. -/
theorem connects_split {js : Path} {p q : Point}
    (h : connects moves js p q = true) :
    walk moves js p.1 = q.1 ∧
      (walk moves js p.2 = q.2 ∨ walk moves js p.2 = q.2 ^^^ q.1) := by
  unfold connects at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨_, h1⟩, h2⟩ := h
  refine ⟨eq_of_beq h1, ?_⟩
  rcases h2 with h2 | h2
  · exact Or.inl (eq_of_beq h2)
  · exact Or.inr (eq_of_beq h2)

/-- Jeder zulässige Punkt ist das Kennzahlpaar eines Schlüssels. -/
theorem key_of_admissible (hg : DualColumns P gs) {p : Point}
    (hu : admissible d gs p = true) :
    ∃ a : LineKey P, covecCode a.l = p.1 ∧ covecCode a.b = p.2 := by
  obtain ⟨h1, h2, h3⟩ := admissible_split hu
  have hr := (validPair_range (P := P) (gs := gs)
    (fun l => DualColumns.apply hg l) (⟨p.1, h1⟩, ⟨p.2, h2⟩)).mp h3
  obtain ⟨a, ha⟩ := hr
  -- Beide Komponenten werden als natürliche Zahlen verglichen.
  have hl : (pairKey P a).1.val = p.1 := by rw [ha]
  have hb : (pairKey P a).2.val = p.2 := by rw [ha]
  exact ⟨a, (pairKey_fst_val P a).symm.trans hl,
    (pairKey_snd_val P a).symm.trans hb⟩

/-- Ein vertauschender Basiswechsel, der einen Schlüssel durch Rückzug in
einen anderen überführt, erhält den Eintrag. -/
theorem lineCell_pull (hp : GoodPlaces d m ps) (hg : DualColumns P gs)
    (hk : k ≤ 4) (a b : LineKey P) (h : P * Q = Q * P)
    (hl : pullForm Q a.l = b.l)
    (hb : pullForm Q a.b = b.b ∨ pullForm Q a.b = b.b + b.l) :
    lineCell d m k ps gs (covecCode a.l) (covecCode a.b) =
      lineCell d m k ps gs (covecCode b.l) (covecCode b.b) := by
  rw [lineCell_eq hp hg a hk, lineCell_eq hp hg b hk,
    Intrinsic.TensorKey.value_fiber _ (by omega),
    Intrinsic.TensorKey.value_fiber _ (by omega)]
  exact Intrinsic.fiber_codes h a b hl hb _

/-- Wirkt eine Route wie der Rückzug unter einem mit P vertauschenden
Basiswechsel, so haben ihre zulässigen Endpunkte denselben Eintrag. -/
theorem cell_of_motion (hp : GoodPlaces d m ps) (hg : DualColumns P gs)
    (hk : k ≤ 4) {p q : Point} (hu : admissible d gs p = true)
    (hv : admissible d gs q = true) {js : Path}
    (hc : connects moves js p q = true)
    (hw : ∃ Q : First d, P * Q = Q * P ∧
      ∀ l : Covec d, walk moves js (covecCode l) = covecCode (pullForm Q l)) :
    lineCell d m k ps gs p.1 p.2 = lineCell d m k ps gs q.1 q.2 := by
  obtain ⟨a, hal, hab⟩ := key_of_admissible hg hu
  obtain ⟨b, hbl, hbb⟩ := key_of_admissible hg hv
  obtain ⟨R, hR, hW⟩ := hw
  obtain ⟨h1, h2⟩ := connects_split hc
  -- Die erste Linearform wird genau auf die erste Linearform abgebildet.
  have hl : pullForm R a.l = b.l := by
    apply covecCode_inj
    calc
      covecCode (pullForm R a.l) = walk moves js (covecCode a.l) :=
        (hW a.l).symm
      _ = walk moves js p.1 := by rw [hal]
      _ = q.1 := h1
      _ = covecCode b.l := hbl.symm
  -- Die zweite Linearform ist nur bis auf Addition der ersten bestimmt.
  have hs : covecCode (pullForm R a.b) = walk moves js p.2 := by
    rw [← hW a.b, hab]
  have hb : pullForm R a.b = b.b ∨ pullForm R a.b = b.b + b.l := by
    rcases h2 with h | h
    · left
      apply covecCode_inj
      exact hs.trans (h.trans hbb.symm)
    · right
      apply covecCode_inj
      have hx : q.2 ^^^ q.1 = covecCode b.b ^^^ covecCode b.l := by
        rw [hbb, hbl]
      exact hs.trans (h.trans (hx.trans (covec_add b.b b.l).symm))
  -- Der Vergleich der Schlüssel wird auf die Punkte zurückgeführt.
  have hcell := lineCell_pull hp hg hk a b hR hl hb
  rw [hal, hab, hbl, hbb] at hcell
  exact hcell

end Gruppen2048.Binary.Third.Pairing.Route
