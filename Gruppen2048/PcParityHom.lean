module

public import Gruppen2048.PcBinaryCharacter

@[expose] public section

/-!
# Paritätshomomorphismen auf Produkten von Gruppen der Ordnung zwei

Umkehrung zu `binary_character`: Zu jeder nichtleeren, duplikatfreien Liste
von Koordinaten und jeder nichttrivialen Involution `u` einer Gruppe `A` gibt
es einen nichttrivialen Homomorphismus vom Produkt nach `A`, der genau die
Parität der Koordinaten in der Liste misst.
-/

namespace Gruppen2048.PC

/-! ### Linearität der Parität -/

/-- Die Parität ist additiv bezüglich des punktweisen exklusiven Oder. -/
theorem parity_bitSum_xor {ι : Type} (b c : ι → Bool) :
    ∀ t : List ι,
      bitSum (fun i => b i ^^ c i) t = (bitSum b t ^^ bitSum c t)
  | [] => rfl
  | i :: is => by
    have h := parity_bitSum_xor b c is
    simp only [bitSum, h]
    cases b i <;> cases c i <;> cases bitSum b is <;> cases bitSum c is <;> rfl

/-- Verschwinden alle Bits an den Listeneinträgen, so ist die Parität `false`. -/
theorem parity_bitSum_eq_false {ι : Type} (b : ι → Bool) :
    ∀ t : List ι, (∀ i, i ∈ t → b i = false) → bitSum b t = false
  | [], _ => rfl
  | i :: is, h => by
    have h1 : b i = false := h i (List.mem_cons.2 (Or.inl rfl))
    have h2 : bitSum b is = false :=
      parity_bitSum_eq_false b is (fun j hj => h j (List.mem_cons.2 (Or.inr hj)))
    simp [bitSum, h1, h2]

/-- Ist nur das Bit am Kopf der Liste gesetzt, so ist die Parität `true`. -/
theorem parity_bitSum_single {ι : Type} (b : ι → Bool) (j : ι) (is : List ι)
    (hj : b j = true) (h : ∀ i, i ∈ is → b i = false) :
    bitSum b (j :: is) = true := by
  have h2 : bitSum b is = false := parity_bitSum_eq_false b is h
  simp [bitSum, hj, h2]

/-! ### Das Bit eines Gruppenelements -/

/-- Das Bit eines Gruppenelements: `true` genau für Elemente ungleich `1`. -/
noncomputable def parityFlag {G : Type} [Group G] (x : G) : Bool :=
  @decide (x ≠ 1) (Classical.propDecidable _)


theorem parityFlag_one {G : Type} [Group G] : parityFlag (1 : G) = false := by
  have h : ¬ ((1 : G) ≠ 1) := fun h => h rfl
  unfold parityFlag
  exact @decide_eq_false _ (Classical.propDecidable _) h

theorem parityFlag_of_ne {G : Type} [Group G] {x : G} (h : x ≠ 1) :
    parityFlag x = true := by
  unfold parityFlag
  exact @decide_eq_true _ (Classical.propDecidable _) h

/-- In einer Gruppe der Ordnung zwei ist das Bit multiplikativ. -/
theorem parityFlag_mul {G : Type} [Group G] {z : G} (hz : z ≠ 1)
    (hall : ∀ x : G, x = 1 ∨ x = z) (hs : z ^ 2 = 1) (x y : G) :
    parityFlag (x * y) = (parityFlag x ^^ parityFlag y) := by
  have hzz : z * z = 1 := (pow_two z).symm.trans hs
  rcases hall x with hx | hx
  · rw [hx, one_mul, parityFlag_one, Bool.false_xor]
  · rcases hall y with hy | hy
    · rw [hy, mul_one, parityFlag_one, Bool.xor_false]
    · rw [hx, hy, hzz, parityFlag_one, parityFlag_of_ne hz, Bool.xor_self]

/-- Das Bit des durch `b` ausgewählten Elements ist wieder `b`. -/
theorem parityFlag_ite {G : Type} [Group G] {z : G} (hz : z ≠ 1) (b : Bool) :
    parityFlag (if b then z else 1) = b := by
  cases b
  · exact parityFlag_one
  · exact parityFlag_of_ne hz

/-! ### Der Wert eines Bits in der Zielgruppe -/

/-- Der Wert eines Bits: `u` für `true` und `1` für `false`. -/
def parityVal {A : Type} [Group A] (u : A) (b : Bool) : A :=
  if b then u else 1

theorem parityVal_false {A : Type} [Group A] (u : A) :
    parityVal u false = 1 := rfl

theorem parityVal_true {A : Type} [Group A] (u : A) :
    parityVal u true = u := rfl

theorem parityVal_cases {A : Type} [Group A] (u : A) (b : Bool) :
    parityVal u b = 1 ∨ parityVal u b = u := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Für eine Involution `u` überführt `parityVal u` das exklusive Oder in das
Produkt. -/
theorem parityVal_xor {A : Type} [Group A] {u : A} (huu : u * u = 1)
    (a b : Bool) :
    parityVal u (a ^^ b) = parityVal u a * parityVal u b := by
  cases a
  · cases b
    · exact (mul_one (1 : A)).symm
    · exact (one_mul u).symm
  · cases b
    · exact (mul_one u).symm
    · exact huu.symm

/-! ### Der Paritätshomomorphismus -/

/-- Der Homomorphismus, der einem Produktelement die Parität seiner Bits an
den Einträgen der Liste `t` zuordnet, realisiert durch die Involution `u`. -/
noncomputable def parityHom {ι A : Type} [Group A] {D : ι → Type}
    [∀ i, Group (D i)] (z : ∀ i, D i) (hz : ∀ i, z i ≠ 1)
    (hall : ∀ i, ∀ x : D i, x = 1 ∨ x = z i) (hs : ∀ i, z i ^ 2 = 1)
    (u : A) (hu : u ^ 2 = 1) (t : List ι) : (∀ i, D i) →* A where
  toFun x := parityVal u (bitSum (fun i => parityFlag (x i)) t)
  map_one' := by
    have h : bitSum (fun i => parityFlag ((1 : ∀ i, D i) i)) t = false :=
      parity_bitSum_eq_false _ t (fun i _ => parityFlag_one (G := D i))
    exact (congrArg (parityVal u) h).trans (parityVal_false u)
  map_mul' x y := by
    have huu : u * u = 1 := (pow_two u).symm.trans hu
    have h1 : bitSum (fun i => parityFlag ((x * y) i)) t =
        bitSum (fun i => parityFlag (x i) ^^ parityFlag (y i)) t :=
      bitSum_congr t
        (fun i _ => parityFlag_mul (hz i) (hall i) (hs i) (x i) (y i))
    have h2 : bitSum (fun i => parityFlag (x i) ^^ parityFlag (y i)) t =
        (bitSum (fun i => parityFlag (x i)) t ^^
          bitSum (fun i => parityFlag (y i)) t) :=
      parity_bitSum_xor (fun i => parityFlag (x i)) (fun i => parityFlag (y i)) t
    exact (congrArg (parityVal u) (h1.trans h2)).trans (parityVal_xor huu _ _)

theorem parityHom_apply {ι A : Type} [Group A] {D : ι → Type}
    [∀ i, Group (D i)] (z : ∀ i, D i) (hz : ∀ i, z i ≠ 1)
    (hall : ∀ i, ∀ x : D i, x = 1 ∨ x = z i) (hs : ∀ i, z i ^ 2 = 1)
    (u : A) (hu : u ^ 2 = 1) (t : List ι) (x : ∀ i, D i) :
    parityHom z hz hall hs u hu t x =
      parityVal u (bitSum (fun i => parityFlag (x i)) t) := rfl

/-- Umkehrung zu `binary_character`: Jede nichtleere, duplikatfreie Liste von
Koordinaten liefert einen nichttrivialen Homomorphismus mit Werten in
`{1, u}`, der die Parität über diese Liste misst. -/
theorem parity_hom {ι A : Type} [Group A] {D : ι → Type} [∀ i, Group (D i)] (z : ∀ i, D i)
    (hz : ∀ i, z i ≠ 1) (hall : ∀ i, ∀ x : D i, x = 1 ∨ x = z i) (hs : ∀ i, z i ^ 2 = 1)
    (u : A) (hu : u^2=1) (hu' : u ≠ 1)
    (t : List ι) (hn : t.Nodup) (hne : t ≠ []) :
    ∃ f : (∀ i, D i) →* A, (∀ x, f x = 1 ∨ f x = u) ∧ (∃ x, f x ≠ 1) ∧
      ∀ b : ι → Bool, f (fun i => if b i then z i else 1) = if bitSum b t then u else 1 := by
  refine ⟨parityHom z hz hall hs u hu t, ?_, ?_, ?_⟩
  · -- Es treten nur die Werte `1` und `u` auf.
    intro x
    exact parityVal_cases u (bitSum (fun i => parityFlag (x i)) t)
  · -- Das Einheitsbit am Kopf der Liste wird auf `u` abgebildet.
    cases t with
    | nil => exact absurd rfl hne
    | cons j is =>
      classical
      have hj : j ∉ is := (List.nodup_cons.1 hn).1
      have h1 : parityFlag (if j = j then z j else 1) = true := by
        rw [ite_eq_left (rfl : j = j)]
        exact parityFlag_of_ne (hz j)
      have h2 : ∀ i, i ∈ is →
          parityFlag (if i = j then z i else 1) = false := by
        intro i hi
        have hij : ¬ i = j := fun e => hj (by rw [← e]; exact hi)
        rw [ite_eq_right hij]
        exact parityFlag_one
      have h : bitSum (fun i => parityFlag (if i = j then z i else 1))
          (j :: is) = true :=
        parity_bitSum_single
          (fun i => parityFlag (if i = j then z i else 1)) j is h1 h2
      have h3 : parityVal u
          (bitSum (fun i => parityFlag (if i = j then z i else 1)) (j :: is)) = u :=
        (congrArg (parityVal u) h).trans (parityVal_true u)
      refine ⟨fun i => if i = j then z i else 1, ?_⟩
      intro hf
      exact hu' (h3.symm.trans hf)
  · -- Auf den durch Bits beschriebenen Elementen ergibt sich die Parität.
    intro b
    have h : bitSum (fun i => parityFlag (if b i then z i else 1)) t =
        bitSum b t :=
      bitSum_congr t (fun i _ => parityFlag_ite (hz i) (b i))
    have h' := congrArg (parityVal u) h
    exact h'

end Gruppen2048.PC
