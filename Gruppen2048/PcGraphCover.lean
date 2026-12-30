module

public import Gruppen2048.PcGraphCols
public import Gruppen2048.PcLayerPalette
public import Gruppen2048.PcVectorCover

/-!
# Abdeckung durch Graphen

Ein fünfdimensionaler Raum von Masken, dessen sämtliche nichtleere Summen
einen von null verschiedenen hohen Anteil besitzen, ist der Graph einer
linearen Abbildung. Als Farbe einer Maske dient der hohe Anteil ihrer
Dekodierung. Verschiedene Masken des Raums haben verschiedene Farben, und
da es genau 31 Masken und 31 Farben gibt, tritt jede Farbe auf. Die Urbilder
der Einheitsvektoren liefern die Spalten der gesuchten Abbildung.
-/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Gruppen2048.PC.Plane

/-- Die Liste `vs` enthält genau die Bilder der Vektoren mit nichttrivialem
hohem Anteil unter der injektiven Kodierung durch `bs`. -/
structure GraphData (bs vs : List ℕ) : Prop where
  len : bs.length = 8
  inj : Function.Injective (encode (d := 8) bs)
  mem : ∀ a : ℕ, a ∈ vs ↔ ∃ z : Vec 8, high z ≠ 0 ∧ encode bs z = a

/-! ### Hilfsaussagen über Skalare und Vektoren -/

/-- Im Körper mit zwei Elementen ist jede Verdopplung null. -/
theorem cover_scalar_double : ∀ a : F, a + a = 0 := by decide

/-- Der hohe Anteil ist additiv. -/
theorem cover_high_add (x y : Vec 8) : high (x + y) = high x + high y := by
  funext j
  rfl

/-- Einheitsvektoren sind von null verschieden. -/
theorem cover_unit_ne_zero (j : Fin 5) : (unit j : Vec 5) ≠ 0 := by
  intro h
  have h1 : (unit j : Vec 5) j = 0 := congrFun h j
  have h2 : (unit j : Vec 5) j = 1 := by simp [unit]
  exact absurd (h2.symm.trans h1) (by decide)

variable {bs vs : List ℕ}

/-! ### Farben der Masken -/

/-- Auf einem zulässigen Raum von Masken bestimmt der hohe Anteil den Vektor. -/
theorem GraphData.high_injective (h : GraphData bs vs) {b : Fin 5 → ℕ}
    (hv : ∀ a ∈ maskLines b, a ∈ vs) {u v : Vec 8}
    (hu : encode bs u ∈ maskLines b) (hw : encode bs v ∈ maskLines b)
    (he : high u = high v) : u = v := by
  by_contra hne
  have hne' : encode bs u ≠ encode bs v := fun e => hne (h.inj e)
  -- Die Summe liegt wieder im Raum, hätte aber den hohen Anteil null.
  obtain ⟨t, ht, hte⟩ := (h.mem _).mp (hv _ (maskLines_xor hu hw hne'))
  have hts : t = u + v := h.inj (hte.trans (encode_add h.len u v).symm)
  apply ht
  rw [hts, cover_high_add, he]
  funext j
  exact cover_scalar_double (high v j)

/-- Es gibt eine Färbung durch Zahlen von 1 bis 31, die den hohen Anteil
der Dekodierung beschreibt. -/
theorem GraphData.exists_colour (h : GraphData bs vs) :
    ∃ c : ℕ → ℕ, ∀ a ∈ vs, c a ∈ List.range' 1 31 ∧
      ∀ z : Vec 8, encode bs z = a → unpack 5 (c a) = high z := by
  have hp : ∀ a : ℕ, ∃ n : ℕ, a ∈ vs → n ∈ List.range' 1 31 ∧
      ∀ z : Vec 8, encode bs z = a → unpack 5 n = high z := by
    intro a
    by_cases ha : a ∈ vs
    · obtain ⟨z, hz, he⟩ := (h.mem a).mp ha
      obtain ⟨n, hn, hu⟩ := exists_unpack_lt (high z)
      have hn0 : n ≠ 0 := by
        intro h0
        apply hz
        rw [← hu, h0, unpack_zero]
      refine ⟨n, fun _ => ⟨?_, ?_⟩⟩
      · exact List.mem_range'_1.mpr ⟨by omega, by omega⟩
      · intro y hy
        have e : y = z := h.inj (hy.trans he.symm)
        rw [e]
        exact hu
    · exact ⟨0, fun h' => absurd h' ha⟩
  exact ⟨fun a => (hp a).choose, fun a => (hp a).choose_spec⟩

/-- Jeder von null verschiedene Vektor ist der hohe Anteil einer Maske des Raums. -/
theorem GraphData.exists_high (h : GraphData bs vs) (b : Fin 5 → ℕ)
    (hz : 0 ∉ maskLines b) (hv : ∀ a ∈ maskLines b, a ∈ vs)
    (w : Vec 5) (hw : w ≠ 0) :
    ∃ z : Vec 8, high z = w ∧ encode bs z ∈ maskLines b := by
  obtain ⟨c, hc⟩ := h.exists_colour
  have hinj : ∀ x ∈ maskLines b, ∀ y ∈ maskLines b, c x = c y → x = y := by
    intro x hx y hy hxy
    obtain ⟨u, _, hu⟩ := (h.mem x).mp (hv x hx)
    obtain ⟨v, _, hv'⟩ := (h.mem y).mp (hv y hy)
    have huv : high u = high v :=
      ((hc x (hv x hx)).2 u hu).symm.trans
        ((congrArg (unpack 5) hxy).trans ((hc y (hv y hy)).2 v hv'))
    have e : u = v :=
      h.high_injective hv (by rw [hu]; exact hx) (by rw [hv']; exact hy) huv
    exact hu.symm.trans ((congrArg (encode (d := 8) bs) e).trans hv')
  -- Der Raum hat 31 nichtleere Summen, also ebenso viele wie Farben.
  have hl := maskLines_length b
  have hs := (colour_bound_of_mem c (maskLines b) (List.range' 1 31)
    (maskLines_nodup hz) (fun x hx => (hc x (hv x hx)).1) hinj).2
  obtain ⟨n, hn, hu⟩ := exists_unpack_lt w
  have hn0 : n ≠ 0 := by
    intro h0
    apply hw
    rw [← hu, h0, unpack_zero]
  have hle : (List.range' 1 31).length ≤ (maskLines b).length := by
    rw [List.length_range']
    omega
  have hmem : n ∈ List.range' 1 31 :=
    List.mem_range'_1.mpr ⟨by omega, by omega⟩
  obtain ⟨a, ha, hca⟩ := hs hle n hmem
  obtain ⟨z, _, hza⟩ := (h.mem a).mp (hv a ha)
  refine ⟨z, ?_, ?_⟩
  · exact ((hc a (hv a ha)).2 z hza).symm.trans
      ((congrArg (unpack 5) hca).trans hu)
  · rw [hza]
    exact ha

/-! ### Der Graph im Raum der Masken -/

/-- Jeder zulässige fünfdimensionale Raum von Masken enthält die Zeilen
eines Graphen. -/
theorem GraphData.rows {bs vs : List ℕ} (h : GraphData bs vs) (b : Fin 5 → ℕ)
    (hz : 0 ∉ maskLines b) (hv : ∀ a ∈ maskLines b, a ∈ vs) :
    ∃ x : Param, ∀ a ∈ rowBits bs x.val, a ∈ maskLines b := by
  have hp : ∀ j : Fin 5, ∃ z : Vec 8, high z = unit j ∧ encode bs z ∈ maskLines b :=
    fun j => h.exists_high b hz hv (unit j) (cover_unit_ne_zero j)
  -- Die Urbilder der Einheitsvektoren sind die Spalten des Graphen.
  obtain ⟨x, hx⟩ := col_exists (fun j => (hp j).choose)
    (fun j => (hp j).choose_spec.1)
  refine ⟨x, ?_⟩
  intro a ha
  have ha' : a ∈ (List.finRange 5).map (fun j => encode bs (col x.val j)) := ha
  obtain ⟨j, _, hj⟩ := List.mem_map.mp ha'
  have e : encode bs (col x.val j) = a := hj
  rw [← e, hx j]
  exact (hp j).choose_spec.2

end Gruppen2048.PC.Graph
