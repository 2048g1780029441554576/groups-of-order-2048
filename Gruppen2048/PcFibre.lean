module

public import Gruppen2048.PcFamily
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# Simultane zentrale Erweiterungen mit gemeinsamem Quotienten

Zu einer Familie von Homomorphismen `π i : G i →* H` bilden wir das
Faserprodukt aller `G i` über `H`. Die Komponente in `H` wird ausdrücklich
mitgeführt, damit auch die leere Familie richtig behandelt wird. Dann ist
das Faserprodukt die Gruppe `H` selbst.

Der Kern der Projektion auf `H` ist das Produkt der einzelnen Kerne. Sind
diese zentral vom Exponenten zwei, so gilt dasselbe für den gemeinsamen Kern.
-/

@[expose] public section

namespace Gruppen2048.PC.Fibre

variable {H : Type} [Group H] {ι : Type} {G : ι → Type} [∀ i, Group (G i)]

/-! ## Das Faserprodukt und seine Projektionen -/

/-- Das Faserprodukt der Familie `π` über der gemeinsamen Gruppe `H`. -/
def bundle (π : ∀ i, G i →* H) : Subgroup (H × (∀ i, G i)) where
  carrier := {p | ∀ i, π i (p.2 i) = p.1}
  one_mem' := by
    intro i
    change π i 1 = 1
    exact map_one (π i)
  mul_mem' := by
    intro a b ha hb i
    have hai : π i (a.2 i) = a.1 := ha i
    have hbi : π i (b.2 i) = b.1 := hb i
    change π i (a.2 i * b.2 i) = a.1 * b.1
    rw [map_mul, hai, hbi]
  inv_mem' := by
    intro a ha i
    have hai : π i (a.2 i) = a.1 := ha i
    change π i (a.2 i)⁻¹ = a.1⁻¹
    rw [map_inv, hai]

/-- Zugehörigkeit zum Faserprodukt bedeutet Verträglichkeit an jeder Stelle. -/
theorem mem_bundle {π : ∀ i, G i →* H} {p : H × (∀ i, G i)} :
    p ∈ bundle π ↔ ∀ i, π i (p.2 i) = p.1 :=
  Iff.rfl

/-- Die Projektion des Faserprodukts auf den gemeinsamen Quotienten. -/
def base (π : ∀ i, G i →* H) : bundle π →* H where
  toFun p := p.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Die Projektion des Faserprodukts auf die `i`-te Erweiterung. -/
def coord (π : ∀ i, G i →* H) (i : ι) : bundle π →* G i where
  toFun p := p.1.2 i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem base_apply (π : ∀ i, G i →* H) (p : bundle π) : base π p = p.1.1 :=
  rfl

theorem coord_apply (π : ∀ i, G i →* H) (i : ι) (p : bundle π) :
    coord π i p = p.1.2 i :=
  rfl

/-- Jede Koordinate liegt über demselben Element von `H`. -/
@[simp]
theorem coord_base (π : ∀ i, G i →* H) (i : ι) (p : bundle π) :
    π i (coord π i p) = base π p :=
  mem_bundle.1 p.2 i

/-- Elemente des Faserprodukts sind durch Basis und Koordinaten bestimmt. -/
theorem bundle_ext {π : ∀ i, G i →* H} {x y : bundle π}
    (hb : base π x = base π y) (hc : ∀ i, coord π i x = coord π i y) :
    x = y :=
  Subtype.ext (Prod.ext hb (funext hc))

/-! ## Surjektivität -/

/-- Sind alle `π i` surjektiv, so auch die Projektion auf `H`. -/
theorem base_surjective {π : ∀ i, G i →* H}
    (hπ : ∀ i, Function.Surjective (π i)) :
    Function.Surjective (base π) := by
  intro h
  have hex : ∀ i, ∃ g : G i, π i g = h := fun i => hπ i h
  choose g hg using hex
  exact ⟨⟨(h, g), mem_bundle.2 hg⟩, rfl⟩

/-- Sind alle `π i` surjektiv, so auch jede Koordinatenprojektion. An der
Stelle `i` wird das vorgegebene Element gewählt, sonst irgendein Urbild. -/
theorem coord_surjective {π : ∀ i, G i →* H}
    (hπ : ∀ i, Function.Surjective (π i)) (i : ι) :
    Function.Surjective (coord π i) := by
  intro g
  have hex : ∀ j, ∃ x : G j, π j x = π i g ∧ (i = j → HEq x g) := by
    intro j
    by_cases h : i = j
    · subst h
      exact ⟨g, rfl, fun _ => HEq.refl g⟩
    · obtain ⟨x, hx⟩ := hπ j (π i g)
      exact ⟨x, hx, fun h' => absurd h' h⟩
  choose x hx hxi using hex
  have hc : x i = g := eq_of_heq (hxi i rfl)
  exact ⟨⟨(π i g, x), mem_bundle.2 hx⟩, hc⟩

/-! ## Der gemeinsame Kern -/

/-- Die Koordinaten eines Kernelements liegen in den einzelnen Kernen. -/
theorem coord_mem_ker {π : ∀ i, G i →* H} {x : bundle π}
    (hx : x ∈ (base π).ker) (i : ι) : coord π i x ∈ (π i).ker :=
  MonoidHom.mem_ker.2 ((coord_base π i x).trans (MonoidHom.mem_ker.1 hx))

/-- Der Kern der Projektion auf `H` ist das Produkt der einzelnen Kerne. -/
def kerEquiv (π : ∀ i, G i →* H) :
    (base π).ker ≃* (∀ i, (π i).ker) where
  toFun p := fun i => ⟨coord π i p.1, coord_mem_ker p.2 i⟩
  invFun q :=
    ⟨⟨(1, fun i => (q i).1),
      mem_bundle.2 fun i => MonoidHom.mem_ker.1 (q i).2⟩,
      MonoidHom.mem_ker.2 rfl⟩
  left_inv := by
    intro p
    have h : base π p.1 = 1 := MonoidHom.mem_ker.1 p.2
    apply Subtype.ext
    refine bundle_ext ?_ ?_
    · exact h.symm
    · intro i
      rfl
  right_inv := by
    intro q
    funext i
    exact Subtype.ext rfl
  map_mul' := by
    intro p q
    funext i
    exact Subtype.ext rfl

/-- Haben alle einzelnen Kerne die Ordnung zwei, so hat der gemeinsame Kern
die Ordnung `2 ^ |ι|`. Die Endlichkeit der Gruppen `G i` wird dafür nicht
benötigt und deshalb nicht vorausgesetzt. -/
theorem ker_card {π : ∀ i, G i →* H} [Fintype ι]
    (hk : ∀ i, Nat.card (π i).ker = 2) :
    Nat.card (base π).ker = 2 ^ Fintype.card ι := by
  rw [Nat.card_congr (kerEquiv π).toEquiv, Nat.card_pi]
  simp only [hk, Finset.prod_const, Finset.card_univ]

/-- Sind alle einzelnen Kerne zentral vom Exponenten zwei, so gilt dies auch
für den gemeinsamen Kern im Faserprodukt. -/
theorem ker_central {π : ∀ i, G i →* H}
    (hz : ∀ i, ∀ x ∈ (π i).ker, x ^ 2 = 1 ∧ x ∈ Subgroup.center (G i)) :
    ∀ x ∈ (base π).ker, x ^ 2 = 1 ∧ x ∈ Subgroup.center (bundle π) := by
  intro x hx
  have hb : base π x = 1 := MonoidHom.mem_ker.1 hx
  have hi : ∀ i, coord π i x ∈ (π i).ker := coord_mem_ker hx
  constructor
  · refine bundle_ext ?_ ?_
    · rw [map_pow, hb, one_pow, map_one]
    · intro i
      rw [map_pow, map_one]
      exact (hz i _ (hi i)).1
  · rw [Subgroup.mem_center_iff]
    intro y
    refine bundle_ext ?_ ?_
    · rw [map_mul, map_mul, hb, mul_one, one_mul]
    · intro i
      rw [map_mul, map_mul]
      exact Subgroup.mem_center_iff.1 (hz i _ (hi i)).2 (coord π i y)

/-! ## Universelle Eigenschaft -/

variable {K : Type} [Group K]

/-- Verträgliche Homomorphismen in `H` und in alle `G i` liefern einen
Homomorphismus in das Faserprodukt. -/
def lift (π : ∀ i, G i →* H) (φ : K →* H) (f : ∀ i, K →* G i)
    (hf : ∀ i k, π i (f i k) = φ k) : K →* bundle π where
  toFun k := ⟨(φ k, fun i => f i k), mem_bundle.2 fun i => hf i k⟩
  map_one' := by
    have h0 : φ 1 = 1 := map_one φ
    have h1 : ∀ i, f i 1 = 1 := fun i => map_one (f i)
    refine bundle_ext ?_ ?_
    · exact h0
    · intro i
      exact h1 i
  map_mul' := by
    intro k l
    have h0 : φ (k * l) = φ k * φ l := map_mul φ k l
    have h1 : ∀ i, f i (k * l) = f i k * f i l := fun i => map_mul (f i) k l
    refine bundle_ext ?_ ?_
    · exact h0
    · intro i
      exact h1 i

@[simp]
theorem base_lift (π : ∀ i, G i →* H) (φ : K →* H) (f : ∀ i, K →* G i)
    (hf : ∀ i k, π i (f i k) = φ k) (k : K) :
    base π (lift π φ f hf k) = φ k :=
  rfl

@[simp]
theorem coord_lift (π : ∀ i, G i →* H) (φ : K →* H) (f : ∀ i, K →* G i)
    (hf : ∀ i k, π i (f i k) = φ k) (i : ι) (k : K) :
    coord π i (lift π φ f hf k) = f i k :=
  rfl

/-- Homomorphismen in das Faserprodukt sind gleich, wenn sie in der Basis und
in allen Koordinaten übereinstimmen. -/
theorem hom_ext {π : ∀ i, G i →* H} {g h : K →* bundle π}
    (hb : ∀ k, base π (g k) = base π (h k))
    (hc : ∀ i k, coord π i (g k) = coord π i (h k)) : g = h :=
  MonoidHom.ext fun k => bundle_ext (hb k) fun i => hc i k

/-- Der Homomorphismus `lift` ist durch seine Komponenten eindeutig bestimmt. -/
theorem lift_unique {π : ∀ i, G i →* H} {φ : K →* H} {f : ∀ i, K →* G i}
    (hf : ∀ i k, π i (f i k) = φ k) (g : K →* bundle π)
    (hb : ∀ k, base π (g k) = φ k)
    (hc : ∀ i k, coord π i (g k) = f i k) : g = lift π φ f hf := by
  refine hom_ext ?_ ?_
  · intro k
    exact hb k
  · intro i k
    exact hc i k

/-- Der Kern von `lift` besteht aus den Elementen, die in der Basis und in
allen Koordinaten trivial werden. -/
theorem mem_ker_lift {π : ∀ i, G i →* H} {φ : K →* H} {f : ∀ i, K →* G i}
    (hf : ∀ i k, π i (f i k) = φ k) (k : K) :
    k ∈ (lift π φ f hf).ker ↔ φ k = 1 ∧ ∀ i, f i k = 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    constructor
    · have h0 := congrArg (base π) h
      rw [base_lift, map_one] at h0
      exact h0
    · intro i
      have h1 := congrArg (coord π i) h
      rw [coord_lift, map_one] at h1
      exact h1
  · rintro ⟨h0, h1⟩
    refine bundle_ext ?_ ?_
    · rw [base_lift, map_one]
      exact h0
    · intro i
      rw [coord_lift, map_one]
      exact h1 i

end Gruppen2048.PC.Fibre
