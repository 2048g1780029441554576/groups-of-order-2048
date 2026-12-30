module

public import Gruppen2048.PcLayerLine
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Der Schnitt einer zentralen Schicht durch den Kern eines Charakters

Es sei `K` eine zentrale Untergruppe von `G`, in der jedes Quadrat trivial
ist, und `f : K →* A` ein nichttrivialer Homomorphismus, der höchstens die
Werte `1` und `u` annimmt. Der Kern von `f`, aufgefasst als Untergruppe `N`
von `G`, ist normal in `G` und hat Index zwei in `K`. Das Bild von `K` in
`G ⧸ N` besteht aus `1` und einer zentralen Involution `v`, und `f` lässt sich
an diesem Bild ablesen.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ## Der Kern als Untergruppe der ganzen Gruppe -/

/-- Der Kern eines Homomorphismus `f` auf `K`, aufgefasst als Untergruppe
von `G`. -/
def kernelSlice {G A : Type} [Group G] [Group A] (K : Subgroup G)
    (f : K →* A) : Subgroup G :=
  f.ker.map K.subtype

theorem mem_kernelSlice {G A : Type} [Group G] [Group A] {K : Subgroup G}
    {f : K →* A} {g : G} :
    g ∈ kernelSlice K f ↔ ∃ h : g ∈ K, f ⟨g, h⟩ = 1 := by
  constructor
  · intro hg
    change g ∈ f.ker.map K.subtype at hg
    obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.mp hg
    subst hyg
    exact ⟨y.property, MonoidHom.mem_ker.mp hy⟩
  · rintro ⟨h, hfg⟩
    change g ∈ f.ker.map K.subtype
    exact Subgroup.mem_map.mpr ⟨⟨g, h⟩, MonoidHom.mem_ker.mpr hfg, rfl⟩

/-- Ein Element von `K` liegt genau dann im Schnitt, wenn `f` dort trivial
ist. -/
theorem coe_mem_kernelSlice {G A : Type} [Group G] [Group A] {K : Subgroup G}
    {f : K →* A} {x : K} :
    (x : G) ∈ kernelSlice K f ↔ f x = 1 := by
  constructor
  · intro h
    obtain ⟨_, h2⟩ := mem_kernelSlice.mp h
    exact h2
  · intro h
    exact mem_kernelSlice.mpr ⟨x.property, h⟩

theorem kernelSlice_le {G A : Type} [Group G] [Group A] (K : Subgroup G)
    (f : K →* A) : kernelSlice K f ≤ K := by
  intro g hg
  obtain ⟨h, _⟩ := mem_kernelSlice.mp hg
  exact h

/-- Ist `K` zentral, so ist der Schnitt normal in `G`. -/
theorem kernelSlice_normal {G A : Type} [Group G] [Group A] {K : Subgroup G}
    (f : K →* A) (hc : ∀ x ∈ K, x ∈ Subgroup.center G) :
    (kernelSlice K f).Normal := by
  refine ⟨?_⟩
  intro n hn g
  have hgn : g * n = n * g :=
    Subgroup.mem_center_iff.mp (hc n (kernelSlice_le K f hn)) g
  rw [hgn, mul_assoc, mul_inv_cancel, mul_one]
  exact hn

/-! ## Der Index des Schnitts -/

/-- Nimmt `f` nur die Werte `1` und `u` an, so liegt das Produkt zweier
Elemente außerhalb des Kerns wieder im Kern. -/
theorem mul_mem_kernelSlice {G A : Type} [Group G] [Group A] {K : Subgroup G}
    {f : K →* A} {u : A} (hsq : ∀ x ∈ K, x ^ 2 = 1)
    (hf : ∀ x, f x = 1 ∨ f x = u) {x y : K} (hy : f y ≠ 1) (hx : f x ≠ 1) :
    (y : G) * (x : G) ∈ kernelSlice K f := by
  have hxu : f x = u := (hf x).resolve_left hx
  have hyu : f y = u := (hf y).resolve_left hy
  have hyx : f y = f x := hyu.trans hxu.symm
  have hxx : x * x = 1 := by
    apply Subtype.ext
    change (x : G) * (x : G) = 1
    rw [← pow_two]
    exact hsq (x : G) x.property
  have h : f (y * x) = 1 := by
    rw [map_mul, hyx, ← map_mul, hxx, map_one]
  have hmem : ((y * x : K) : G) ∈ kernelSlice K f := coe_mem_kernelSlice.mpr h
  exact hmem

/-- Der Kern eines nichttrivialen Homomorphismus mit höchstens den Werten `1`
und `u` hat Index zwei in `K`. -/
theorem card_kernelSlice_mul_two {G A : Type} [Group G] [Finite G] [Group A]
    {K : Subgroup G} {f : K →* A} {u : A} (hsq : ∀ x ∈ K, x ^ 2 = 1)
    (hf : ∀ x, f x = 1 ∨ f x = u) (hne : ∃ x, f x ≠ 1) :
    Nat.card (kernelSlice K f) * 2 = Nat.card K := by
  obtain ⟨x, hx⟩ := hne
  have hxx : (x : G) * (x : G) = 1 := by
    rw [← pow_two]
    exact hsq (x : G) x.property
  have hxN : (x : G) ∉ kernelSlice K f := by
    intro h
    exact hx (coe_mem_kernelSlice.mp h)
  -- `K` wird von `N` und der Nebenklasse von `x` überdeckt.
  have hcov : ∀ g ∈ K, g ∈ kernelSlice K f ∨ g * (x : G) ∈ kernelSlice K f := by
    intro g hg
    by_cases h : f ⟨g, hg⟩ = 1
    · exact Or.inl (mem_kernelSlice.mpr ⟨hg, h⟩)
    · have hmem : ((⟨g, hg⟩ : K) : G) * (x : G) ∈ kernelSlice K f :=
        mul_mem_kernelSlice hsq hf h hx
      exact Or.inr hmem
  exact card_mul_two_of_cover (kernelSlice_le K f) x.property hxN hxx hcov

/-! ## Der Quotient nach dem Schnitt -/

open scoped Classical in
/-- Ein nichttrivialer Charakter `f` auf einer zentralen elementar abelschen
Untergruppe `K` liefert einen Normalteiler `N` von `G` vom Index zwei in `K`.
Im Quotienten `G ⧸ N` wird `K` auf `1` und eine zentrale Involution `v`
abgebildet, und zwar genau nach den Werten von `f`. -/
theorem kernel_slice {G A : Type} [Group G] [Finite G] [Group A] (K : Subgroup G)
    (hz : ∀ x ∈ K, x ^ 2 = 1 ∧ x ∈ Subgroup.center G)
    (f : K →* A) (u : A) (hf : ∀ x, f x = 1 ∨ f x = u) (hne : ∃ x, f x ≠ 1) :
    ∃ (N : Subgroup G) (_ : N.Normal), N ≤ K ∧ Nat.card N * 2 = Nat.card K ∧
      ∃ v : G ⧸ N, v ≠ 1 ∧ v ^ 2 = 1 ∧ v ∈ Subgroup.center (G ⧸ N) ∧
      ∀ x : K, QuotientGroup.mk' N (x : G) = if f x = 1 then 1 else v := by
  have hsq : ∀ x ∈ K, x ^ 2 = 1 := fun x hx => (hz x hx).1
  have hcen : ∀ x ∈ K, x ∈ Subgroup.center G := fun x hx => (hz x hx).2
  have hcard : Nat.card (kernelSlice K f) * 2 = Nat.card K :=
    card_kernelSlice_mul_two hsq hf hne
  have hnormal : (kernelSlice K f).Normal := kernelSlice_normal f hcen
  obtain ⟨x, hx⟩ := hne
  have hxx : (x : G) * (x : G) = 1 := by
    rw [← pow_two]
    exact hsq (x : G) x.property
  have hcx : ∀ g : G, g * (x : G) = (x : G) * g :=
    Subgroup.mem_center_iff.mp (hcen (x : G) x.property)
  -- Elemente des Schnitts werden im Quotienten trivial.
  have hone : ∀ g : G, g ∈ kernelSlice K f →
      QuotientGroup.mk' (kernelSlice K f) g = 1 := by
    intro g hg
    exact (QuotientGroup.eq_one_iff g).mpr hg
  -- Das Bild von `x` hat triviales Quadrat.
  have hvv : QuotientGroup.mk' (kernelSlice K f) (x : G) *
      QuotientGroup.mk' (kernelSlice K f) (x : G) = 1 := by
    rw [← map_mul, hxx, map_one]
  refine ⟨kernelSlice K f, hnormal, kernelSlice_le K f, hcard,
    QuotientGroup.mk' (kernelSlice K f) (x : G), ?_, ?_, ?_, ?_⟩
  · intro h
    have hmem : (x : G) ∈ kernelSlice K f :=
      (QuotientGroup.eq_one_iff (x : G)).mp h
    exact hx (coe_mem_kernelSlice.mp hmem)
  · rw [pow_two]
    exact hvv
  · refine Subgroup.mem_center_iff.mpr ?_
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (kernelSlice K f) q
    rw [← map_mul, ← map_mul, hcx g]
  · intro y
    by_cases hy : f y = 1
    · rw [ite_eq_left hy]
      exact hone (y : G) (coe_mem_kernelSlice.mpr hy)
    · rw [ite_eq_right hy]
      -- Beide Bilder sind zum Bild von `x` invers.
      have hyv : QuotientGroup.mk' (kernelSlice K f) (y : G) *
          QuotientGroup.mk' (kernelSlice K f) (x : G) = 1 := by
        rw [← map_mul]
        exact hone _ (mul_mem_kernelSlice hsq hf hy hx)
      exact mul_right_cancel (hyv.trans hvv.symm)

end Gruppen2048.PC
