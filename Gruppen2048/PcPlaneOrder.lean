module

public import Gruppen2048.PcLineOrbit
public import Gruppen2048.PcLinePlane
public import Gruppen2048.PcLayerPlaneCover

/-!
# Ordnungszertifikate zur Trennung von Ebenen

Jede Ebene besitzt genau eine sortierte Basis a < b < a xor b. Aus deren
ersten beiden Masken wird ein numerischer Schlüssel gebildet. Liegen die
Schlüssel aller Ebenen einer Bahn höchstens bei dem ihres Vertreters und
sind die Vertreter nach Schlüsseln streng aufsteigend sortiert, so kann kein
späterer Vertreter in einer früheren Bahn liegen. Statt aller Paare genügt
daher eine einzige Schranke je Bahn.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Numerischer Schlüssel aus den ersten beiden Masken. -/
def planeKey (bs : List ℕ) : ℕ :=
  match bs with
  | a :: b :: _ => a * 2^64 + b
  | _ => 0

/-- Prüft, ob ein Paar die sortierte Basis einer Ebene ist. -/
def orderedPlane : List ℕ → Bool
  | [a,b] => decide (a < b) && decide (b < (a ^^^ b))
  | _ => false

/-- Prüft, ob eine Liste aus den drei sortierten Masken einer Ebene besteht. -/
def samePlaneList : List ℕ → Bool
  | [a,b,c] => decide (a < b) && decide (b < c) && (a ^^^ b == c)
  | _ => false

/-- Beschreibung der sortierten Basen. -/
theorem orderedPlane_iff {ds : List ℕ} :
    orderedPlane ds = true ↔ ∃ a b, ds = [a,b] ∧ a < b ∧ b < (a ^^^ b) := by
  constructor
  · intro h
    rcases ds with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
    · exact absurd (show false = true from h) (by decide)
    · exact absurd (show false = true from h) (by decide)
    · simp only [orderedPlane, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨a,b,rfl,h.1,h.2⟩
    · exact absurd (show false = true from h) (by decide)
  · rintro ⟨a,b,rfl,hab,hb⟩
    simp only [orderedPlane, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hab,hb⟩

/-- Eine geprüfte Maskenliste hat genau drei aufsteigende Einträge,
deren letzter die Summe der beiden ersten ist. -/
theorem samePlaneList_exists {s : List ℕ} (h : samePlaneList s = true) :
    ∃ a b c, s = [a,b,c] ∧ a < b ∧ b < c ∧ (a ^^^ b) = c := by
  rcases s with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,l⟩⟩⟩⟩
  · exact absurd (show false = true from h) (by decide)
  · exact absurd (show false = true from h) (by decide)
  · exact absurd (show false = true from h) (by decide)
  · simp only [samePlaneList, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨a,b,c,rfl,h.1.1,h.1.2,h.2⟩
  · exact absurd (show false = true from h) (by decide)

/-- Liegen drei aufsteigende Zahlen unter drei aufsteigenden Zahlen,
so stimmen die ersten beiden Einträge überein. -/
theorem sorted_triple_eq {a b c d e f : ℕ} (hab : a < b) (hbc : b < c)
    (hde : d < e) (hef : e < f)
    (ha : a = e ∨ a = d ∨ a = f) (hb : b = e ∨ b = d ∨ b = f)
    (hc : c = e ∨ c = d ∨ c = f) : a = d ∧ b = e := by
  constructor <;> omega

/-- Eine Schranke für die Schlüssel einer Bahn schließt jede Ebene
mit größerem Schlüssel aus dieser Bahn aus. -/
theorem avoids_of_key {ts : List Mark.Lines} {bs ds : List ℕ}
    (ht : ts.all (fun s => samePlaneList s && decide (planeKey s ≤ planeKey bs)) = true)
    (hd : orderedPlane ds = true) (hle : planeKey bs < planeKey ds) :
    Mark.avoids ts ds = true := by
  unfold Mark.avoids
  apply List.all_eq_true.mpr
  intro s hs
  have h := List.all_eq_true.mp ht s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hsame,hkey⟩ := h
  obtain ⟨a,b,c,rfl,hab,hbc,_⟩ := samePlaneList_exists hsame
  obtain ⟨d,e,rfl,hde,hef⟩ := orderedPlane_iff.mp hd
  have hq : ([a,b,c].all ((combos [d,e]).tail.contains ·)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hall
    -- Jede der drei Masken liegt unter den Teilsummen der zweiten Basis.
    have hmem : ∀ x ∈ [a,b,c], x = e ∨ x = d ∨ x = (d ^^^ e) := by
      intro x hx
      have hx' := List.all_eq_true.mp hall x hx
      have hm : x ∈ (combos [d,e]).tail := List.contains_iff_mem.mp hx'
      rw [pair_combos_tail] at hm
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hm
    have ha := hmem a (List.mem_cons.mpr (Or.inl rfl))
    have hb := hmem b (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
    have hc := hmem c (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr
      (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))
    obtain ⟨had,hbe⟩ := sorted_triple_eq hab hbc hde hef ha hb hc
    -- Gleiche Anfänge ergeben gleiche Schlüssel, im Widerspruch zur Schranke.
    have h₁ : a * 2^64 + b ≤ planeKey bs := hkey
    have h₂ : planeKey bs < d * 2^64 + e := hle
    rw [had, hbe] at h₁
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h₁ h₂)
  have hf := congrArg (fun x : Bool => !x) hq
  exact hf

/-- Alle Einträge von `planeBases` sind sortierte Basen. -/
theorem orderedPlane_of_mem {bs vs : List ℕ} (h : bs ∈ planeBases vs) :
    orderedPlane bs = true := by
  obtain ⟨a,_,c,_,hac,hcs,_,he⟩ := mem_planeBases.mp h
  exact orderedPlane_iff.mpr ⟨a,c,he,hac,hcs⟩

/-- Prüft nur benachbarte Schlüssel auf strenges Wachstum. -/
def keyCheck : List (List ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: bs => decide (planeKey a < planeKey b) && keyCheck (b::bs)

/-- Die Prüfung vererbt sich auf den Rest der Liste. -/
theorem keyCheck_tail {a : List ℕ} {rows : List (List ℕ)}
    (h : keyCheck (a :: rows) = true) : keyCheck rows = true := by
  cases rows with
  | nil => simp [keyCheck]
  | cons c rows =>
    simp only [keyCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2

/-- Der erste Schlüssel ist kleiner als alle folgenden. -/
theorem keyCheck_head {a : List ℕ} {rows : List (List ℕ)}
    (h : keyCheck (a :: rows) = true) :
    ∀ b ∈ rows, planeKey a < planeKey b := by
  induction rows generalizing a with
  | nil =>
    intro b hb
    cases hb
  | cons c rows ih =>
    simp only [keyCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h₁,h₂⟩ := h
    intro b hb
    rcases List.mem_cons.mp hb with he | hb'
    · rw [he]
      exact h₁
    · exact Nat.lt_trans h₁ (ih h₂ b hb')

/-- Der Vergleich benachbarter Schlüssel ordnet bereits alle Paare. -/
theorem keyCheck_pairwise {rows : List (List ℕ)} (h : keyCheck rows = true) :
    rows.Pairwise (fun a b => planeKey a < planeKey b) := by
  induction rows with
  | nil => exact List.Pairwise.nil
  | cons a rows ih =>
    exact List.pairwise_cons.mpr ⟨keyCheck_head h,ih (keyCheck_tail h)⟩

/-- Prüft je Bahn die Abgeschlossenheit und eine einzige Schlüsselschranke. -/
def orbitCheck (vs : List ℕ) (act : Mark.LineTable) :
    List (List Mark.Lines) → List (List ℕ) → Bool
  | [], [] => true
  | ts :: tss, bs :: bss =>
    Mark.trapped vs act ts bs &&
      ts.all (fun s => samePlaneList s && decide (planeKey s ≤ planeKey bs)) &&
      orbitCheck vs act tss bss
  | _, _ => false

/-- Bahnschranken und geordnete Vertreter liefern die paarweise Trennung. -/
theorem separates_of_key {vs : List ℕ} {act : Mark.LineTable}
    {tss : List (List Mark.Lines)} {rows : List (List ℕ)}
    (hc : orbitCheck vs act tss rows = true)
    (ho : ∀ ds ∈ rows, orderedPlane ds = true)
    (hk : rows.Pairwise (fun a b => planeKey a < planeKey b)) :
    Mark.separates vs act tss rows = true := by
  induction rows generalizing tss with
  | nil =>
    cases tss with
    | nil => simp only [Mark.separates]
    | cons ts tss => exact absurd (show false = true from hc) (by decide)
  | cons bs rows ih =>
    cases tss with
    | nil => exact absurd (show false = true from hc) (by decide)
    | cons ts tss =>
      simp only [orbitCheck, Bool.and_eq_true] at hc
      obtain ⟨⟨ht,hb⟩,hr⟩ := hc
      obtain ⟨hlt,hp⟩ := List.pairwise_cons.mp hk
      have ho' : ∀ ds ∈ rows, orderedPlane ds = true :=
        fun ds hd => ho ds (List.mem_cons_of_mem _ hd)
      simp only [Mark.separates, Bool.and_eq_true]
      refine ⟨⟨ht,List.all_eq_true.mpr ?_⟩,ih hr ho' hp⟩
      intro ds hd
      exact avoids_of_key hb (ho' ds hd) (hlt ds hd)

/-- Vollständig berechenbare Fassung für Vertreter aus `planeBases`. -/
theorem separates_of_keyCheck {vs ws : List ℕ} {act : Mark.LineTable}
    {tss : List (List Mark.Lines)} {rows : List (List ℕ)}
    (hc : orbitCheck vs act tss rows = true)
    (hm : ∀ ds ∈ rows, ds ∈ planeBases ws)
    (hk : keyCheck rows = true) :
    Mark.separates vs act tss rows = true :=
  separates_of_key hc (fun ds hd => orderedPlane_of_mem (hm ds hd))
    (keyCheck_pairwise hk)

end Gruppen2048.PC
