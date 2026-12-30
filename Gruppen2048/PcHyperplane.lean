module

public import Gruppen2048.PcBasisCover
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

/-!
# Hyperebenen durch fünfdimensionale Maskenräume

Fünf Masken liefern für jede Zeile `r` höchstens `2 ^ 5 = 32` verschiedene
Paritätsmuster. Unter 64 Zeilen stimmen daher zwei Muster überein, und das
XOR dieser beiden Zeilen verschwindet auf dem gesamten Maskenraum.
Damit lässt sich eine Basisabdeckung auf Hyperebenen zurückführen.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ## Hilfssätze -/

/-- Die Nullmaske hat gegen jede Zeile gerade Parität. -/
theorem hyperplane_parity_zero (r : ℕ) : parity (r &&& 0) = false := by
  have h := parity_and_xor r 0 0
  rw [Nat.xor_self, Bool.xor_self] at h
  exact h

/-- Verschwindet eine Zeile auf allen Erzeugern, so auch auf allen
XOR-Kombinationen. -/
theorem hyperplane_combos {r : ℕ} {gs : List ℕ}
    (hg : ∀ g ∈ gs, parity (r &&& g) = false) :
    ∀ x ∈ combos gs, parity (r &&& x) = false := by
  induction gs with
  | nil =>
    intro x hx
    have hx0 : x = 0 := by simpa [combos] using hx
    rw [hx0]
    exact hyperplane_parity_zero r
  | cons a as ih =>
    intro x hx
    have has := ih (fun g hm => hg g (List.mem_cons_of_mem a hm))
    have ha : parity (r &&& a) = false := hg a (by simp)
    rcases (mem_combos_cons a as x).1 hx with hy | ⟨y, hy, rfl⟩
    · exact has x hy
    · exact (parity_and_xor_of ha (has y hy)).trans (by decide)

/-- Elemente des Listenrests liegen in der ganzen Liste. -/
theorem hyperplane_mem_of_tail {x : ℕ} : ∀ {l : List ℕ}, x ∈ l.tail → x ∈ l
  | [], hx => hx
  | _ :: _, hx => List.mem_cons_of_mem _ hx

/-- Der boolesche Enthaltenseinstest liefert die Zugehörigkeit. -/
theorem hyperplane_mem_of_contains {ws : List ℕ} {r : ℕ}
    (h : ws.contains r = true) : r ∈ ws := by
  simpa using h

/-- Verschwindet eine Zeile auf allen Basismasken, so auch auf allen
Maskenzeilen. -/
theorem hyperplane_maskLines {k r : ℕ} {b : Fin k → ℕ}
    (hb : ∀ l : Fin k, parity (r &&& b l) = false) :
    ∀ x ∈ maskLines b, parity (r &&& x) = false := by
  intro x hx
  change x ∈ (combos ((List.finRange k).map b)).tail at hx
  refine hyperplane_combos ?_ x (hyperplane_mem_of_tail hx)
  intro g hg
  obtain ⟨l, _, rfl⟩ := List.mem_map.1 hg
  exact hb l

/-! ## Schubfachprinzip -/

/-- Sind die paarweisen XOR-Werte von 64 Zeilen nicht null und wieder in der
Liste, so verschwindet eine nichttriviale Zeile auf dem ganzen Maskenraum. -/
theorem maskLines_hyperplane {ws : List ℕ}
    (h : ∀ i j : Fin 64, i ≠ j → ws.contains (ws[i.val]! ^^^ ws[j.val]!) = true ∧
      (ws[i.val]! ^^^ ws[j.val]!) ≠ 0) (b : Fin 5 → ℕ) :
    ∃ r ∈ ws, r ≠ 0 ∧ ∀ x ∈ maskLines b, parity (r &&& x) = false := by
  -- Zwei verschiedene Zeilen haben dasselbe Paritätsmuster.
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (i : Fin 64) (l : Fin 5) => parity (ws[i.val]! &&& b l)) (by simp)
  refine ⟨ws[i.val]! ^^^ ws[j.val]!, hyperplane_mem_of_contains (h i j hij).1,
    (h i j hij).2, hyperplane_maskLines ?_⟩
  -- Auf jeder Basismaske heben sich die gleichen Paritäten auf.
  intro l
  have hl : parity (ws[i.val]! &&& b l) = parity (ws[j.val]! &&& b l) :=
    congrFun hf l
  rw [parity_mask_xor, hl, Bool.xor_self]

/-! ## Rückführung der Basisabdeckung -/

/-- Eine Basisabdeckung folgt aus den Abdeckungen aller Hyperebenen, die
durch die nichttrivialen Zeilen aus `ws` gegeben sind. -/
theorem hyperplane_basisCover {ws vs : List ℕ} {rows : List (List ℕ)}
    (h : ∀ i j : Fin 64, i ≠ j → ws.contains (ws[i.val]! ^^^ ws[j.val]!) = true ∧
      (ws[i.val]! ^^^ ws[j.val]!) ≠ 0)
    (hc : ∀ r ∈ ws, r ≠ 0 → BasisCover 5 (vs.filter fun x => !(parity (r &&& x))) rows) :
    BasisCover 5 vs rows := by
  intro b h0 hb
  obtain ⟨r, hr, hr0, hp⟩ := maskLines_hyperplane h b
  refine hc r hr hr0 b h0 ?_
  intro a ha
  refine List.mem_filter.2 ⟨hb a ha, ?_⟩
  simp [hp a ha]

end Gruppen2048.PC
