module

public import Gruppen2048.PcLayerPlaneCover

/-!
# Abdeckung aller dreidimensionalen Räume durch sortierte Basen

Ein dreidimensionaler Unterraum besitzt genau sieben nichtleere Masken.
Wir wählen a als kleinste Maske, b als kleinste der übrigen Masken und
c als kleinste Maske außerhalb der Ebene {a, b, a xor b}. Addiert man
zu c ein Element dieser Ebene, so bleibt die Summe außerhalb der Ebene.
Aus der Minimalität von c folgt daher c < a xor c, c < b xor c und
c < a xor b xor c. Es genügt also, die sortierten Paare aus `planeBases`
um solche Masken c zu ergänzen.
Zwischen c und a xor b wird keine Ungleichung verlangt.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Alle Ergänzungen eines Paares [a,b] um eine Maske c, die in ihrer
Nebenklasse nach der Ebene {0, a, b, a xor b} minimal ist. -/
def triples3 (vs : List ℕ) (u : List ℕ) : List (List ℕ) :=
  match u with
  | [a,b] => (vs.filter fun c => decide (b < c) && decide (c < (a ^^^ c)) &&
      decide (c < (b ^^^ c)) && decide (c < (a ^^^ b ^^^ c)) &&
      vs.contains (a ^^^ c) && vs.contains (b ^^^ c) && vs.contains (a ^^^ b ^^^ c)).map
        (fun c => [a,b,c])
  | _ => []

/-- Die sortierten Tripel über allen sortierten Paaren. -/
def tripleBases (vs : List ℕ) : List (List ℕ) :=
  (planeBases vs).flatMap (triples3 vs)

/-! ## Beschreibung der Einträge -/

theorem triples3_pair (vs : List ℕ) (a b : ℕ) :
    triples3 vs [a,b] =
      (vs.filter fun c => decide (b < c) && decide (c < (a ^^^ c)) &&
        decide (c < (b ^^^ c)) && decide (c < (a ^^^ b ^^^ c)) &&
        vs.contains (a ^^^ c) && vs.contains (b ^^^ c) &&
        vs.contains (a ^^^ b ^^^ c)).map (fun c => [a,b,c]) :=
  rfl

/-- Beschreibung der Einträge von `triples3` über einem Paar. -/
theorem mem_triples3 {vs ys : List ℕ} {a b : ℕ} :
    ys ∈ triples3 vs [a,b] ↔
      ∃ c ∈ vs, b < c ∧ c < (a ^^^ c) ∧ c < (b ^^^ c) ∧ c < (a ^^^ b ^^^ c) ∧
        (a ^^^ c) ∈ vs ∧ (b ^^^ c) ∈ vs ∧ (a ^^^ b ^^^ c) ∈ vs ∧ ys = [a,b,c] := by
  rw [triples3_pair, List.mem_map]
  constructor
  · rintro ⟨c,hc,he⟩
    obtain ⟨hcv,ht⟩ := List.mem_filter.mp hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ht
    obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := ht
    exact ⟨c,hcv,h1,h2,h3,h4,h5,h6,h7,he.symm⟩
  · rintro ⟨c,hc,h1,h2,h3,h4,h5,h6,h7,he⟩
    refine ⟨c,List.mem_filter.mpr ⟨hc,?_⟩,he.symm⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
    exact ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩

/-- Beschreibung der Einträge von `tripleBases`. -/
theorem mem_tripleBases {vs ys : List ℕ} :
    ys ∈ tripleBases vs ↔
      ∃ a ∈ vs, ∃ b ∈ vs, ∃ c ∈ vs,
        a < b ∧ b < (a ^^^ b) ∧ (a ^^^ b) ∈ vs ∧
        b < c ∧ c < (a ^^^ c) ∧ c < (b ^^^ c) ∧ c < (a ^^^ b ^^^ c) ∧
        (a ^^^ c) ∈ vs ∧ (b ^^^ c) ∈ vs ∧ (a ^^^ b ^^^ c) ∈ vs ∧ ys = [a,b,c] := by
  rw [tripleBases, List.mem_flatMap]
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨a,ha,b,hb,hab,hbs,hs,rfl⟩ := mem_planeBases.mp hu
    obtain ⟨c,hc,h1,h2,h3,h4,h5,h6,h7,he⟩ := mem_triples3.mp h
    exact ⟨a,ha,b,hb,c,hc,hab,hbs,hs,h1,h2,h3,h4,h5,h6,h7,he⟩
  · rintro ⟨a,ha,b,hb,c,hc,hab,hbs,hs,h1,h2,h3,h4,h5,h6,h7,he⟩
    exact ⟨[a,b],mem_planeBases.mpr ⟨a,ha,b,hb,hab,hbs,hs,rfl⟩,
      mem_triples3.mpr ⟨c,hc,h1,h2,h3,h4,h5,h6,h7,he⟩⟩

/-- Jeder Eintrag von `tripleBases` besteht aus genau drei Masken. -/
theorem length_of_mem_tripleBases {vs ys : List ℕ} (h : ys ∈ tripleBases vs) :
    ys.length = 3 := by
  obtain ⟨a,_,b,_,c,_,_,_,_,_,_,_,_,_,_,_,he⟩ := mem_tripleBases.mp h
  subst he
  rfl

/-! ## Kleinste Elemente außerhalb einer verbotenen Liste -/

/-- Eine wiederholungsfreie Liste ist höchstens so lang wie jede Liste,
die alle ihre Elemente enthält. -/
theorem triple_length_le_of_nodup {xs ys : List ℕ} (hn : xs.Nodup)
    (hs : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨ha,hn'⟩ := List.nodup_cons.mp hn
    have hm : a ∈ ys := hs a List.mem_cons_self
    have hi : xs.length ≤ (ys.erase a).length := by
      apply ih hn'
      intro x hx
      have hne : x ≠ a := by
        intro he
        subst he
        exact ha hx
      exact (List.mem_erase_of_ne hne).mpr (hs x (List.mem_cons_of_mem _ hx))
    have hp : 0 < ys.length := List.length_pos_of_mem hm
    rw [List.length_erase_of_mem hm] at hi
    rw [List.length_cons]
    omega

/-- Jede erfüllbare Eigenschaft natürlicher Zahlen hat ein kleinstes Beispiel. -/
theorem exists_least_nat {p : ℕ → Prop} (h : ∃ n, p n) :
    ∃ m, p m ∧ ∀ x, p x → m ≤ x := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hq : ∃ x, p x ∧ x < n
    · obtain ⟨x,hx,hlt⟩ := hq
      exact ih x hlt hx
    · exact ⟨n,hn,fun x hx => Nat.le_of_not_lt fun hlt => hq ⟨x,hx,hlt⟩⟩

/-- Ist eine wiederholungsfreie Liste länger als die Liste F der verbotenen
Werte, so besitzt sie ein kleinstes Element außerhalb von F. -/
theorem exists_least_not_mem {l F : List ℕ} (hn : l.Nodup) (hl : F.length < l.length) :
    ∃ m ∈ l, m ∉ F ∧ ∀ x ∈ l, x ∉ F → m ≤ x := by
  have he : ∃ m, m ∈ l ∧ m ∉ F := by
    apply Classical.byContradiction
    intro h
    have hle : l.length ≤ F.length :=
      triple_length_le_of_nodup hn (fun x hx =>
        Classical.byContradiction fun hx' => h ⟨x,hx,hx'⟩)
    omega
  obtain ⟨m,⟨hm,hF⟩,hmin⟩ := exists_least_nat he
  exact ⟨m,hm,hF,fun x hx hxF => hmin x ⟨hx,hxF⟩⟩

/-! ## Minimalität in Nebenklassen -/

/-- Die drei Masken einer Ebene sind zusammen mit der Null unter XOR
abgeschlossen. -/
theorem plane_xor_mem {a b u v : ℕ} (hu : u ∈ [a,b,a ^^^ b]) (hv : v ∈ [a,b,a ^^^ b]) :
    u ^^^ v = 0 ∨ (u ^^^ v) ∈ [a,b,a ^^^ b] := by
  have h1 : a ^^^ (a ^^^ b) = b := kernel_xor_cancel a b
  have h2 : b ^^^ (a ^^^ b) = a := by
    rw [Nat.xor_comm a b]
    exact kernel_xor_cancel b a
  have h3 : (a ^^^ b) ^^^ a = b := (Nat.xor_comm _ _).trans h1
  have h4 : (a ^^^ b) ^^^ b = a := (Nat.xor_comm _ _).trans h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv ⊢
  rcases hu with hu | hu | hu
  · rcases hv with hv | hv | hv
    · exact Or.inl (by rw [hu, hv, Nat.xor_self])
    · exact Or.inr (Or.inr (Or.inr (by rw [hu, hv])))
    · exact Or.inr (Or.inr (Or.inl (by rw [hu, hv, h1])))
  · rcases hv with hv | hv | hv
    · exact Or.inr (Or.inr (Or.inr (by rw [hu, hv, Nat.xor_comm b a])))
    · exact Or.inl (by rw [hu, hv, Nat.xor_self])
    · exact Or.inr (Or.inl (by rw [hu, hv, h2]))
  · rcases hv with hv | hv | hv
    · exact Or.inr (Or.inr (Or.inl (by rw [hu, hv, h3])))
    · exact Or.inr (Or.inl (by rw [hu, hv, h4]))
    · exact Or.inl (by rw [hu, hv, Nat.xor_self])

/-- Es sei c das kleinste Element von l außerhalb von F, und F sei
zusammen mit der Null unter Addition von u ∈ F abgeschlossen. Dann liegt
u xor c in l und ist echt größer als c. -/
theorem lt_xor_of_least {l F : List ℕ} {u c : ℕ} (h0 : 0 ∉ l)
    (hc : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → (x ^^^ y) ∈ l)
    (hu : u ∈ l) (hcl : c ∈ l) (hcF : c ∉ F) (huF : u ∈ F)
    (hF : ∀ v ∈ F, u ^^^ v = 0 ∨ (u ^^^ v) ∈ F)
    (hmin : ∀ x ∈ l, x ∉ F → c ≤ x) :
    (u ^^^ c) ∈ l ∧ c < (u ^^^ c) := by
  have huc : u ≠ c := by
    intro h
    rw [h] at huF
    exact hcF huF
  have hs : (u ^^^ c) ∈ l := hc u hu c hcl huc
  -- Läge die Summe in F, so wäre c Null oder selbst ein Element von F.
  have hnot : (u ^^^ c) ∉ F := by
    intro hv
    have h := hF _ hv
    rw [kernel_xor_cancel] at h
    rcases h with h | h
    · rw [h] at hcl
      exact h0 hcl
    · exact hcF h
  -- Gleichheit würde u = 0 erzwingen.
  have hne : c ≠ (u ^^^ c) := by
    intro h
    have hz : c ^^^ (u ^^^ c) = u := by
      rw [Nat.xor_comm u c]
      exact kernel_xor_cancel c u
    rw [← h, Nat.xor_self] at hz
    apply h0
    rw [hz]
    exact hu
  exact ⟨hs,Nat.lt_of_le_of_ne (hmin _ hs hnot) hne⟩

/-! ## Sortierte Basen aus drei Masken -/

/-- Jede wiederholungsfreie, unter Summen verschiedener Elemente
abgeschlossene Liste ohne Null mit mindestens vier Einträgen enthält ein
sortiertes Tripel samt allen seinen Summen. -/
theorem exists_sorted_triple {l : List ℕ} (h0 : 0 ∉ l) (hn : l.Nodup)
    (hl : 4 ≤ l.length)
    (hc : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → (x ^^^ y) ∈ l) :
    ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l,
      a < b ∧ b < (a ^^^ b) ∧ (a ^^^ b) ∈ l ∧
      b < c ∧ c < (a ^^^ c) ∧ c < (b ^^^ c) ∧ c < (a ^^^ b ^^^ c) ∧
      (a ^^^ c) ∈ l ∧ (b ^^^ c) ∈ l ∧ (a ^^^ b ^^^ c) ∈ l := by
  -- a ist das kleinste Element.
  obtain ⟨a,ha,_,hamin⟩ := exists_least_not_mem (F := []) hn
    (by simp only [List.length_nil]; omega)
  -- b ist das kleinste von a verschiedene Element.
  obtain ⟨b,hb,hbF,hbmin⟩ := exists_least_not_mem (F := [a]) hn
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hba : b ≠ a := fun h => hbF (List.mem_singleton.mpr h)
  have hab : a < b := Nat.lt_of_le_of_ne (hamin b hb (by simp)) (Ne.symm hba)
  obtain ⟨hs,hbs⟩ := lt_xor_of_least h0 hc ha hb hbF (List.mem_singleton.mpr rfl)
    (fun v hv => Or.inl (by rw [List.mem_singleton.mp hv, Nat.xor_self])) hbmin
  -- c ist das kleinste Element außerhalb der von a und b erzeugten Ebene.
  obtain ⟨c,hcl,hcF,hcmin⟩ := exists_least_not_mem (F := [a,b,a ^^^ b]) hn
    (by simp only [List.length_cons, List.length_nil]; omega)
  have haP : a ∈ [a,b,a ^^^ b] := List.mem_cons.mpr (Or.inl rfl)
  have hbP : b ∈ [a,b,a ^^^ b] :=
    List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  have hsP : (a ^^^ b) ∈ [a,b,a ^^^ b] :=
    List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr rfl))))
  have hca : c ∉ [a] := fun h =>
    hcF (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))
  have hne : b ≠ c := by
    intro h
    apply hcF
    rw [← h]
    exact hbP
  have hbc : b < c := Nat.lt_of_le_of_ne (hbmin c hcl hca) hne
  have key : ∀ u, u ∈ l → u ∈ [a,b,a ^^^ b] → (u ^^^ c) ∈ l ∧ c < (u ^^^ c) :=
    fun u hu huP => lt_xor_of_least h0 hc hu hcl hcF huP
      (fun v hv => plane_xor_mem huP hv) hcmin
  obtain ⟨ma,la⟩ := key a ha haP
  obtain ⟨mb,lb⟩ := key b hb hbP
  obtain ⟨ms,ls⟩ := key (a ^^^ b) hs hsP
  exact ⟨a,ha,b,hb,c,hcl,hab,hbs,hs,hbc,la,lb,ls,ma,mb,ms⟩

/-- Die sortierten Tripel decken alle dreidimensionalen Räume mit
zulässigen Masken ab. -/
theorem tripleBases_cover (vs : List ℕ) : BasisCover 3 vs (tripleBases vs) := by
  intro d hz hs
  have hl : (maskLines d).length + 1 = 8 :=
    maskLines_length d
  obtain ⟨a,ha,b,hb,c,hc,hab,hbs,hm,hbc,la,lb,ls,ma,mb,ms⟩ :=
    exists_sorted_triple (l := maskLines d) hz (maskLines_nodup hz) (by omega)
      (fun _ hu _ hv huv => maskLines_xor hu hv huv)
  refine ⟨[a,b,c],mem_tripleBases.mpr
    ⟨a,hs a ha,b,hs b hb,c,hs c hc,hab,hbs,hs _ hm,hbc,la,lb,ls,
      hs _ ma,hs _ mb,hs _ ms,rfl⟩,?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with h | h
  · rw [h]
    exact ha
  · rcases List.mem_cons.mp h with h' | h'
    · rw [h']
      exact hb
    · rw [List.mem_singleton.mp h']
      exact hc

end Gruppen2048.PC
