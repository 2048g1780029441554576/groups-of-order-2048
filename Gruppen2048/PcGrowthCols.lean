module

public import Gruppen2048.PcFrameLabel
public import Gruppen2048.PcMaskEncode
public import Gruppen2048.PcMaskSpan
public import Gruppen2048.PcTerminalFast

/-!
# Wachstumstest auf den Spalten des normierten Lösungsraums

Die normierten Masken bilden den XOR-Aufspann der Liste `normalCols`. Ob eine
Maske die Reihe verlängert, hängt nur von ihrem Schnitt mit `growthMask` ab,
und dieser Schnitt ist linear. Es genügt deshalb, die Erzeuger zu prüfen.
Trifft genau eine Spalte die Wachstumsmaske, so entscheidet allein die
zugehörige Koordinate über das Wachstum.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Erzeuger des Raums aller normierten Masken. -/
def normalCols (rs : Code) :=
  kernelGens (liftSize rs) (Tests.masks (extTests rs 0) ++ (pivots rs).map (fun i => 2^i))

/-- Kein Erzeuger trifft die Wachstumsmaske. -/
def noGrowth (rs : Code) := (normalCols rs).all (fun a => (a &&& growthMask rs) == 0)

/-! ## Der Aufspann der Spalten -/

/-- Die normierten Masken sind entweder der ganze Aufspann oder leer. -/
theorem normalBits_eq_ite (rs : Code) :
    normalBits rs =
      if Tests.aligned (extTests rs 0) = true then combos (normalCols rs) else [] :=
  rfl

/-- Jede normierte Maske liegt im Aufspann der Spalten. -/
theorem mem_combos_normalCols {rs : Code} {b : ℕ} (hb : b ∈ normalBits rs) :
    b ∈ combos (normalCols rs) := by
  rw [normalBits_eq_ite] at hb
  by_cases ha : Tests.aligned (extTests rs 0) = true
  · rw [ite_eq_left ha] at hb
    exact hb
  · rw [ite_eq_right ha] at hb
    simp at hb

/-- Bei einer realisierten Präsentation ist das System lösbar. Die normierten
Masken sind dann genau der Aufspann der Spalten. -/
theorem normalCols_eq {rs : Code} (h : Realizes rs) (hb : Bounded rs) :
    normalBits rs = combos (normalCols rs) := by
  obtain ⟨_, _, _, hp⟩ := h
  -- Die Nullmaske ist immer eine Lösung, also ist die Liste nicht leer.
  have h0 := hp.zero_mem_normalBits hb
  rw [normalBits_eq_ite] at h0 ⊢
  by_cases ha : Tests.aligned (extTests rs 0) = true
  · exact ite_eq_left ha
  · rw [ite_eq_right ha] at h0
    simp at h0

/-! ## Schnitte mit einer festen Maske -/

/-- Der Schnitt mit einer festen Maske ist additiv. -/
theorem growth_xor_and (a b g : ℕ) :
    (a ^^^ b) &&& g = (a &&& g) ^^^ (b &&& g) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> cases g.testBit k <;> rfl

/-- Verfehlen alle Erzeuger eine Maske, so verfehlt sie der ganze Aufspann. -/
theorem combos_and_eq_zero {g : ℕ} (as : List ℕ) :
    (∀ a ∈ as, a &&& g = 0) → ∀ b ∈ combos as, b &&& g = 0 := by
  induction as with
  | nil =>
    intro _ b hb
    have hb0 : b = 0 := by simpa [combos] using hb
    rw [hb0, Nat.zero_and]
  | cons a as ih =>
    intro h b hb
    have ht : ∀ c ∈ as, c &&& g = 0 := fun c hc => h c (List.mem_cons_of_mem a hc)
    have ha : a &&& g = 0 := h a List.mem_cons_self
    have hb' : b ∈ combos as ++ (combos as).map (fun x => a ^^^ x) := hb
    rcases List.mem_append.mp hb' with hb1 | hb1
    · exact ih ht b hb1
    · obtain ⟨c, hc, hcb⟩ := List.mem_map.mp hb1
      have hcb' : a ^^^ c = b := hcb
      rw [← hcb', growth_xor_and, ha, ih ht c hc, Nat.xor_self]

/-- Trifft kein Erzeuger die Wachstumsmaske, so verlängert keine normierte
Maske die Reihe. -/
theorem noGrowth_empty {rs : Code} (ht : noGrowth rs = true) : viable rs growsFast = [] := by
  have hg : ∀ a ∈ normalCols rs, a &&& growthMask rs = 0 := by
    intro a ha
    have h' : ((a &&& growthMask rs) == 0) = true := List.all_eq_true.mp ht a ha
    exact beq_iff_eq.mp h'
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  have hb' : b ∈ (normalBits rs).filter (growsFast rs) := hb
  obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb'
  have hb3 : (b &&& growthMask rs != 0) = true := hb2
  exact (bne_iff_ne.mp hb3)
    (combos_and_eq_zero (normalCols rs) hg b (mem_combos_normalCols hb1))

/-! ## Wachstum in Koordinaten -/

/-- Der Körper mit zwei Elementen enthält nur null und eins. -/
theorem growth_scalar : ∀ a : F, a = 0 ∨ a = 1 := by decide

/-- Ein Bit ist durch sein Bild im Zweierkörper bestimmt. -/
theorem growth_bit_inj : ∀ p q : Bool,
    (if p = true then (1 : F) else 0) = (if q = true then (1 : F) else 0) → p = q := by
  intro p q
  cases p <;> cases q <;> decide

/-- Jedes Bit der Kodierung ist die Linearkombination der Spaltenbits. -/
theorem encode_bit_sum {d : ℕ} {bs : List ℕ} (hl : bs.length = d) (x : Vec d) (k : ℕ) :
    (if (encode bs x).testBit k = true then (1 : F) else 0) =
      ∑ j : Fin d, x j * (if (bs[j.val]!).testBit k = true then (1 : F) else 0) := by
  -- Bit k wird bereits in Dimension k+1 sichtbar.
  have h := congrFun (unpack_encode (m := k + 1) hl x) ⟨k, Nat.lt_add_one k⟩
  rw [Finset.sum_apply] at h
  refine h.trans ?_
  exact Finset.sum_congr rfl (fun j _ => rfl)

/-- Trifft höchstens die Spalte i eine Maske, so hängt der Schnitt der
Kodierung mit dieser Maske nur von der Koordinate i ab. -/
theorem encode_and_mask {d : ℕ} {bs : List ℕ} {i : Fin d} {g : ℕ}
    (hl : bs.length = d) (hz : ∀ j : Fin d, j ≠ i → bs[j.val]! &&& g = 0)
    (x : Vec d) :
    encode bs x &&& g = if x i = 0 then 0 else bs[i.val]! &&& g := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hg : g.testBit k = true
  · have hb := encode_bit_sum hl x k
    -- In der Summe bleibt nur der Summand zur Spalte i übrig.
    have hs : ∑ j : Fin d, x j * (if (bs[j.val]!).testBit k = true then (1 : F) else 0) =
        x i * (if (bs[i.val]!).testBit k = true then (1 : F) else 0) := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        have h0 : (bs[j.val]! &&& g).testBit k = (0 : ℕ).testBit k := by
          rw [hz j hj]
        rw [Nat.testBit_and, hg, Bool.and_true, Nat.zero_testBit] at h0
        have h1 : (if (bs[j.val]!).testBit k = true then (1 : F) else 0) = 0 :=
          ite_eq_right (Bool.eq_false_iff.mp h0)
        rw [h1, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hs] at hb
    rcases growth_scalar (x i) with ha | ha
    · rw [ha, zero_mul] at hb
      have he : (encode bs x).testBit k = false :=
        growth_bit_inj _ false (hb.trans (ite_eq_right Bool.false_ne_true).symm)
      rw [ite_eq_left ha, Nat.testBit_and, he, Bool.false_and, Nat.zero_testBit]
    · have hn : x i ≠ 0 := by
        rw [ha]
        decide
      rw [ha, one_mul] at hb
      have he : (encode bs x).testBit k = (bs[i.val]!).testBit k :=
        growth_bit_inj _ _ hb
      rw [ite_eq_right hn, Nat.testBit_and, Nat.testBit_and, he]
  · -- Außerhalb der Maske verschwinden beide Seiten.
    have hg' : g.testBit k = false := Bool.eq_false_iff.mpr hg
    by_cases hx : x i = 0
    · rw [ite_eq_left hx, Nat.testBit_and, hg', Bool.and_false, Nat.zero_testBit]
    · rw [ite_eq_right hx, Nat.testBit_and, Nat.testBit_and, hg', Bool.and_false, Bool.and_false]

/-- Trifft genau die Spalte i die Wachstumsmaske, so verlängert die Kodierung
von x die Reihe genau dann, wenn die Koordinate i nicht verschwindet. -/
theorem encode_growth {d : ℕ} {bs : List ℕ} {i : Fin d} {rs : Code}
    (hl : bs.length = d) (hu : bs[i.val]! &&& growthMask rs ≠ 0)
    (hz : ∀ j : Fin d, j ≠ i → bs[j.val]! &&& growthMask rs = 0)
    (x : Vec d) : growsFast rs (encode bs x) = true ↔ x i ≠ 0 := by
  have he := encode_and_mask hl hz x
  change (encode bs x &&& growthMask rs != 0) = true ↔ x i ≠ 0
  rw [bne_iff_ne, he]
  by_cases hx : x i = 0
  · rw [ite_eq_left hx]
    exact ⟨fun h => absurd rfl h, fun h => absurd hx h⟩
  · rw [ite_eq_right hx]
    exact ⟨fun _ => hx, fun _ => hu⟩

end Gruppen2048.PC.Plane
