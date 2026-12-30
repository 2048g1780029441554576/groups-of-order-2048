module

public import Gruppen2048.PcFibre

@[expose] public section

/-!
# Binäre Charaktere auf Produkten von Gruppen der Ordnung zwei

Ein nichttrivialer Homomorphismus von einem Produkt zweielementiger Gruppen,
der nur die Werte `1` und `u` annimmt, ist die Parität einer nichtleeren
Teilliste der Koordinaten.
-/

namespace Gruppen2048.PC

/-- Die Parität der Bits `b i` über alle Einträge `i` einer Liste. -/
def bitSum {ι : Type} (b : ι → Bool) : List ι → Bool
  | [] => false
  | i :: is => b i ^^ bitSum b is

/-- Die Parität hängt nur von den Bits an den Listeneinträgen ab. -/
theorem bitSum_congr {ι : Type} {b c : ι → Bool} :
    ∀ t : List ι, (∀ i, i ∈ t → b i = c i) → bitSum b t = bitSum c t
  | [], _ => rfl
  | i :: is, h => by
    have h1 : b i = c i := h i (List.mem_cons.2 (Or.inl rfl))
    have h2 : bitSum b is = bitSum c is :=
      bitSum_congr is (fun j hj => h j (List.mem_cons.2 (Or.inr hj)))
    simp only [bitSum, h1, h2]

/-- Das Produktelement, das an den Stellen mit gesetztem Bit den Wert `z i`
und sonst den Wert `1` hat. -/
def bitPick {ι : Type} {D : ι → Type} [∀ i, Group (D i)] (z : ∀ i, D i)
    (b : ι → Bool) (i : ι) : D i :=
  if b i then z i else 1

theorem bitPick_true {ι : Type} {D : ι → Type} [∀ i, Group (D i)]
    (z : ∀ i, D i) (b : ι → Bool) (i : ι) (h : b i = true) :
    bitPick z b i = z i := by
  simp [bitPick, h]

theorem bitPick_false {ι : Type} {D : ι → Type} [∀ i, Group (D i)]
    (z : ∀ i, D i) (b : ι → Bool) (i : ι) (h : b i = false) :
    bitPick z b i = 1 := by
  simp [bitPick, h]

/-- Ist das Bit bei `i` gesetzt, so lässt sich die Koordinate `i` als Faktor
abspalten. Dabei ist `e` das Einheitsbit bei `i`, und `c` entsteht aus `b`
durch Löschen des Bits bei `i`. -/
theorem bitPick_split {ι : Type} {D : ι → Type} [∀ i, Group (D i)]
    (z : ∀ i, D i) (b e c : ι → Bool) (i : ι)
    (hbi : b i = true) (hei : e i = true) (he : ∀ j, j ≠ i → e j = false)
    (hci : c i = false) (hcj : ∀ j, j ≠ i → c j = b j) :
    bitPick z b = bitPick z e * bitPick z c := by
  funext j
  rw [Pi.mul_apply]
  by_cases h : j = i
  · have h1 : b j = true := by rw [h]; exact hbi
    have h2 : e j = true := by rw [h]; exact hei
    have h3 : c j = false := by rw [h]; exact hci
    rw [bitPick_true z b j h1, bitPick_true z e j h2,
      bitPick_false z c j h3, mul_one]
  · rw [bitPick_false z e j (he j h), one_mul]
    simp only [bitPick, hcj j h]

/-- Ist das Bit bei `i` nicht gesetzt, so ändert sein Löschen nichts. -/
theorem bitPick_drop {ι : Type} {D : ι → Type} [∀ i, Group (D i)]
    (z : ∀ i, D i) (b c : ι → Bool) (i : ι)
    (hbi : b i = false) (hci : c i = false)
    (hcj : ∀ j, j ≠ i → c j = b j) :
    bitPick z b = bitPick z c := by
  funext j
  by_cases h : j = i
  · have h1 : b j = false := by rw [h]; exact hbi
    have h2 : c j = false := by rw [h]; exact hci
    rw [bitPick_false z b j h1, bitPick_false z c j h2]
  · simp only [bitPick, hcj j h]

/-- Induktive Fassung: Auf den Elementen, deren Bits außerhalb von `l`
verschwinden, ist `f` die Parität einer Teilliste von `l`. -/
theorem exists_parity_sublist {ι A : Type} [Group A] {D : ι → Type}
    [∀ i, Group (D i)] (z : ∀ i, D i)
    (f : (∀ i, D i) →* A) (u : A) (hu : u ^ 2 = 1)
    (hf : ∀ x, f x = 1 ∨ f x = u) (l : List ι) :
    l.Nodup → ∃ t : List ι, t.Sublist l ∧
      ∀ b : ι → Bool, (∀ i, i ∉ l → b i = false) →
        f (bitPick z b) = if bitSum b t then u else 1 := by
  classical
  have huu : u * u = 1 := by
    rw [← pow_two]
    exact hu
  induction l with
  | nil =>
    intro _
    refine ⟨[], List.Sublist.refl _, ?_⟩
    intro b hb
    have h1 : bitPick z b = 1 := by
      funext i
      rw [Pi.one_apply]
      exact bitPick_false z b i (hb i (by simp))
    simp [h1, bitSum]
  | cons i is ih =>
    intro hn
    have hni := List.nodup_cons.1 hn
    obtain ⟨t, hts, ht⟩ := ih hni.2
    have hit : i ∉ t := fun h => hni.1 (hts.subset h)
    -- Das Einheitsbit bei `i`.
    obtain ⟨e, hei, he⟩ : ∃ e : ι → Bool,
        e i = true ∧ ∀ j, j ≠ i → e j = false :=
      ⟨fun j => decide (j = i), by simp, fun j hj => by simp [hj]⟩
    -- Nach Löschen des Bits bei `i` greift die Induktionsvoraussetzung.
    have hcut : ∀ b : ι → Bool, (∀ j, j ∉ i :: is → b j = false) →
        ∃ c : ι → Bool, c i = false ∧ (∀ j, j ≠ i → c j = b j) ∧
          f (bitPick z c) = if bitSum b t then u else 1 := by
      intro b hb
      refine ⟨fun j => if j = i then false else b j, by simp,
        fun j hj => by simp [hj], ?_⟩
      have hc : bitSum (fun j => if j = i then false else b j) t
          = bitSum b t := by
        refine bitSum_congr t ?_
        intro j hj
        have hji : j ≠ i := fun h => hit (h ▸ hj)
        simp [hji]
      rw [← hc]
      apply ht
      intro j hj
      by_cases h : j = i
      · simp [h]
      · have hbj : b j = false :=
          hb j (fun hm => (List.mem_cons.1 hm).elim h hj)
        simp [h, hbj]
    rcases hf (bitPick z e) with h1 | h1
    · -- Die Koordinate `i` trägt nichts bei.
      refine ⟨t, List.Sublist.cons i hts, ?_⟩
      intro b hb
      obtain ⟨c, hci, hcj, hfc⟩ := hcut b hb
      cases hbi : b i with
      | false =>
        rw [bitPick_drop z b c i hbi hci hcj]
        exact hfc
      | true =>
        rw [bitPick_split z b e c i hbi hei he hci hcj, map_mul, h1, one_mul]
        exact hfc
    · -- Die Koordinate `i` gehört zur Parität.
      refine ⟨i :: t, by simpa using hts, ?_⟩
      intro b hb
      obtain ⟨c, hci, hcj, hfc⟩ := hcut b hb
      cases hbi : b i with
      | false =>
        have hsum : bitSum b (i :: t) = bitSum b t := by
          simp [bitSum, hbi]
        rw [bitPick_drop z b c i hbi hci hcj, hsum]
        exact hfc
      | true =>
        have hsum : bitSum b (i :: t) = !bitSum b t := by
          simp [bitSum, hbi]
        rw [bitPick_split z b e c i hbi hei he hci hcj, map_mul, h1, hfc, hsum]
        cases bitSum b t with
        | false => simp
        | true => simp [huu]

/-- Ein nichttrivialer Homomorphismus mit Werten in `{1, u}` auf einem Produkt
zweielementiger Gruppen ist die Parität einer nichtleeren Teilliste der
Koordinaten. -/
theorem binary_character {ι A : Type} [Group A] {D : ι → Type} [∀ i, Group (D i)] (z : ∀ i, D i)
    (hall : ∀ i, ∀ x : D i, x = 1 ∨ x = z i)
    (f : (∀ i, D i) →* A) (u : A) (hu : u^2=1)
    (hf : ∀ x, f x = 1 ∨ f x = u) (hne : ∃ x, f x ≠ 1)
    (l : List ι) (hn : l.Nodup) (hc : ∀ i, i ∈ l) :
    ∃ t : List ι, t.Sublist l ∧ t ≠ [] ∧ ∀ b : ι → Bool, f (fun i => if b i then z i else 1) = if bitSum b t then u else 1 := by
  classical
  obtain ⟨t, hts, ht⟩ := exists_parity_sublist z f u hu hf l hn
  have hpar : ∀ b : ι → Bool,
      f (bitPick z b) = if bitSum b t then u else 1 :=
    fun b => ht b (fun i hi => absurd (hc i) hi)
  refine ⟨t, hts, ?_, fun b => hpar b⟩
  intro hnil
  obtain ⟨x, hx⟩ := hne
  apply hx
  -- Jedes Element des Produkts wird durch einen Bitvektor beschrieben.
  have hex : ∀ i, ∃ c : Bool, x i = if c then z i else 1 := by
    intro i
    rcases hall i (x i) with h | h
    · exact ⟨false, by simp [h]⟩
    · exact ⟨true, by simp [h]⟩
  obtain ⟨b, hxb⟩ : ∃ b : ι → Bool, x = bitPick z b :=
    ⟨fun i => (hex i).choose, funext fun i => (hex i).choose_spec⟩
  have h0 : bitSum b t = false := by
    simp [hnil, bitSum]
  rw [hxb, hpar b]
  simp [h0]

end Gruppen2048.PC
