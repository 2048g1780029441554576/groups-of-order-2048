module

public import Gruppen2048.PcSquarePrefix
public import Gruppen2048.PcSquareWeight

/-!
# Kandidaten für quadraterhaltende Koordinatenwechsel

Ein linearer Koordinatenwechsel `f`, der die Quadratabbildung eines Codes `r`
erhält, ist durch die Bilder `f (2 ^ i)` der Basisvektoren bestimmt. Die Liste
`qCandidates` baut die Wertetabellen solcher Abbildungen schrittweise auf und
verwirft früh alle Tabellen, welche die Gewichte `qWeight` nicht erhalten. Der
Hauptsatz `SquareTransport.mem_bases` besagt, dass dabei kein tatsächlicher
Transport verloren geht.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ### Definitionen -/

/-- Die Wertetabelle `xs` erhält die Gewichte aller Wörter unterhalb von
`2 ^ i`. -/
def qFits (w : ℕ → ℕ) (i : ℕ) (xs : List ℕ) : Bool :=
  (List.range (2 ^ i)).all (fun j => w (xs[j]?.getD 0) == w j)

/-- Alle gewichtserhaltenden Wertetabellen auf den Wörtern unterhalb von
`2 ^ i`, schrittweise durch Wahl des Bildes von `2 ^ i` verlängert. -/
def qCandidates (d : ℕ) (w : ℕ → ℕ) : ℕ → List (List ℕ)
  | 0 => [[0]]
  | i+1 => (qCandidates d w i).flatMap (fun xs =>
     (((List.range (2 ^ d)).filter
       (fun a => !xs.contains a && w a == w (2^i))).map
       (qDouble xs)).filter (qFits w (i+1)))

/-- Die Wertetabelle `xs` erhält die Quadratgleichheit auf allen Paaren
aus `ps`. -/
def qProbes (r : Code) (xs : List ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  ps.all (fun p => sameSq r (xs[p.1]?.getD 0) (xs[p.2]?.getD 0) == sameSq r p.1 p.2)

/-- Die Basisbilder aller Kandidaten, welche die Proben `ps` bestehen. -/
def qBasesWith (d : ℕ) (r : Code) (w : ℕ → ℕ) (ps : List (ℕ × ℕ)) : List (List ℕ) :=
  ((qCandidates d w d).filter (fun xs => qProbes r xs ps)).map
     (fun xs => (List.range d).map (fun i => xs[2^i]?.getD 0))

def qBases (d : ℕ) (r : Code) := qBasesWith d r (qWeight d r)

/-- Eine mit dem Kernel geprüfte Gewichtstabelle vermeidet das wiederholte
Auswerten derselben Quadrate bei jedem einzelnen Basiswechsel. -/
def qLookup (d : ℕ) (r : Code) (ws : List ℕ) (x : ℕ) : ℕ :=
  if x < 2 ^ d then ws[x]?.getD 0 else qWeight d r x

theorem qBases_cached {d : ℕ} {r : Code} {ws : List ℕ} {ps : List (ℕ × ℕ)}
    (hw : (List.range (2 ^ d)).map (qWeight d r) = ws) :
    qBases d r ps = qBasesWith d r (qLookup d r ws) ps := by
  have he : qLookup d r ws = qWeight d r := by
    funext x
    unfold qLookup
    split
    · next hx =>
        rw [← hw]
        exact qPrefix_at (f := qWeight d r) hx
    · rfl
  rw [he]
  rfl

/-! ### Vollständigkeit der Kandidatenliste -/

/-- Ein Transport erhält die Kennzahl der Quadratgleichheit. -/
theorem SquareTransport.candidates_sameSq {d : ℕ} {r s : Code} {f : ℕ → ℕ}
    (h : SquareTransport d r s f) {x y : ℕ} (hx : x < 2 ^ d) (hy : y < 2 ^ d) :
    sameSq r (f x) (f y) = sameSq s x y := by
  unfold sameSq
  by_cases hxy : mul s x x = mul s y y
  · rw [if_pos hxy, if_pos ((h.sq x hx y hy).mpr hxy)]
  · rw [if_neg hxy, if_neg (fun hf => hxy ((h.sq x hx y hy).mp hf))]

/-- Jeder Anfang der Wertetabelle eines Transports erhält die Gewichte. -/
theorem SquareTransport.candidates_fits {d : ℕ} {r : Code} {f : ℕ → ℕ}
    (h : SquareTransport d r r f) {i : ℕ} (hi : i ≤ d) :
    qFits (qWeight d r) i (qPrefix f i) = true := by
  unfold qFits
  refine List.all_eq_true.mpr (fun j hj => ?_)
  have hji : j < 2 ^ i := List.mem_range.mp hj
  have hjd : j < 2 ^ d :=
    Nat.lt_of_lt_of_le hji (Nat.pow_le_pow_right (by decide) hi)
  have hw : qWeight d r ((qPrefix f i)[j]?.getD 0) = qWeight d r j := by
    rw [qPrefix_at hji]
    exact h.weight j hjd
  change (qWeight d r ((qPrefix f i)[j]?.getD 0) == qWeight d r j) = true
  exact beq_iff_eq.mpr hw

/-- Jeder Anfang der Wertetabelle eines Transports ist ein Kandidat. -/
theorem SquareTransport.prefix_mem_candidates {d : ℕ} {r : Code} {f : ℕ → ℕ}
    (h : SquareTransport d r r f) :
    ∀ i : ℕ, i ≤ d → qPrefix f i ∈ qCandidates d (qWeight d r) i := by
  intro i
  induction i with
  | zero =>
    intro _
    -- Die Tabelle der Länge eins enthält nur das Bild des Nullworts
    have h0 : f 0 = 0 := h.toQuotLinear.zero
    have hp : qPrefix f 0 = [0] := by
      simp [qPrefix, List.range_succ, h0]
    rw [hp]
    simp [qCandidates]
  | succ i ih =>
    intro hi
    have hid : i < d := Nat.lt_of_succ_le hi
    have hmem : qPrefix f i ∈ qCandidates d (qWeight d r) i := ih (Nat.le_of_lt hid)
    have hpow : 2 ^ i < 2 ^ d := Nat.pow_lt_pow_right (by decide) hid
    have hstep : qPrefix f (i+1) = qDouble (qPrefix f i) (f (2^i)) :=
      h.toQuotLinear.prefix_succ hid
    have hfresh : f (2^i) ∉ qPrefix f i := h.toQuotLinear.prefix_fresh hid
    -- Die verdoppelte Tabelle erhält weiterhin alle Gewichte
    have hfit : qFits (qWeight d r) (i+1) (qDouble (qPrefix f i) (f (2^i))) = true := by
      rw [← hstep]
      exact h.candidates_fits hi
    have hw : qWeight d r (f (2^i)) = qWeight d r (2^i) := h.weight (2^i) hpow
    have hc : (qPrefix f i).contains (f (2^i)) = false := by
      simpa using hfresh
    rw [hstep, qCandidates]
    refine List.mem_flatMap.mpr ⟨qPrefix f i, hmem, ?_⟩
    refine List.mem_filter.mpr ⟨?_, hfit⟩
    refine List.mem_map.mpr ⟨f (2^i), ?_, rfl⟩
    refine List.mem_filter.mpr
      ⟨List.mem_range.mpr (h.toQuotLinear.bound (2^i) hpow), ?_⟩
    -- Das neue Basisbild ist frisch und hat das richtige Gewicht
    change (!(qPrefix f i).contains (f (2^i)) &&
      qWeight d r (f (2^i)) == qWeight d r (2^i)) = true
    simp only [hc, hw, Bool.not_false, Bool.true_and, beq_self_eq_true]

/-- Die volle Wertetabelle eines Transports besteht alle Proben. -/
theorem SquareTransport.candidates_probes {d : ℕ} {r : Code} {f : ℕ → ℕ}
    (h : SquareTransport d r r f) {ps : List (ℕ × ℕ)}
    (hp : ∀ p ∈ ps, p.1 < 2 ^ d ∧ p.2 < 2 ^ d) :
    qProbes r (qPrefix f d) ps = true := by
  unfold qProbes
  refine List.all_eq_true.mpr (fun p hpp => ?_)
  have h1 : p.1 < 2 ^ d := (hp p hpp).1
  have h2 : p.2 < 2 ^ d := (hp p hpp).2
  have hs : sameSq r ((qPrefix f d)[p.1]?.getD 0) ((qPrefix f d)[p.2]?.getD 0) =
      sameSq r p.1 p.2 := by
    have e1 : (qPrefix f d)[p.1]?.getD 0 = f p.1 := qPrefix_at h1
    have e2 : (qPrefix f d)[p.2]?.getD 0 = f p.2 := qPrefix_at h2
    exact (congrArg₂ (sameSq r) e1 e2).trans (h.candidates_sameSq h1 h2)
  change (sameSq r ((qPrefix f d)[p.1]?.getD 0) ((qPrefix f d)[p.2]?.getD 0) ==
    sameSq r p.1 p.2) = true
  exact beq_iff_eq.mpr hs

/-- Die Basisbilder jedes Transports von `r` auf sich kommen in der
berechneten Liste `qBases` vor. -/
theorem SquareTransport.mem_bases {d : ℕ} {r : Code} {f : ℕ → ℕ}
    (h : SquareTransport d r r f)
    {ps : List (ℕ × ℕ)} (hp : ∀ p ∈ ps, p.1 < 2 ^ d ∧ p.2 < 2 ^ d) :
    (List.range d).map (fun i => f (2 ^ i)) ∈ qBases d r ps := by
  unfold qBases qBasesWith
  refine List.mem_map.mpr ⟨qPrefix f d, List.mem_filter.mpr
    ⟨h.prefix_mem_candidates d (Nat.le_refl d), h.candidates_probes hp⟩, ?_⟩
  change (List.range d).map (fun i => (qPrefix f d)[2^i]?.getD 0) =
    (List.range d).map (fun i => f (2 ^ i))
  refine List.map_congr_left (fun i hi => ?_)
  have hpow : 2 ^ i < 2 ^ d :=
    Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hi)
  exact qPrefix_at (f := f) (i := d) (j := 2 ^ i) hpow

end Gruppen2048.PC
