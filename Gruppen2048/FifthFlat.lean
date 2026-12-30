module

public import Gruppen2048.FifthProfile

/-!
# Die Kopplung der fünften Schicht

Allgemeine Gleichungen in Klasse fünf (`second_square`, `first_square`,
`third_jacobi`) und ihre Folgen im flachen Fall. Zusammen mit `cyc_bracket`
und `cyc_first` sind das die Kopplungsbedingungen an die beiden letzten
Schichten auf der Ebene der Kommutatoren.
-/

@[expose] public section

namespace Gruppen2048.Fifth

open scoped commutatorElement
open ThirdSingle Chain

variable {G : Type} [Group G]

/-- [w,g²] = [w,g]²·[g,[w,g]] für w aus P₂. -/
theorem Five.second_square (h : Five G) {w : G} (hw : w ∈ series G 2) (g : G) :
    ⁅w,g^2⁆ = ⁅w,g⁆^2 * ⁅g,⁅w,g⁆⁆ := by
  have hc : Commute ⁅g,⁅w,g⁆⁆ ⁅w,g⁆ := by
    apply h.central
    rw [← commutatorElement_inv]
    exact inv_mem (br_mem (br_mem hw g) g)
  rw [bracket_square_right,show g * ⁅w,g⁆ * g⁻¹ = ⁅g,⁅w,g⁆⁆ * ⁅w,g⁆ by
    rw [commutatorElement_def g]; group,hc.eq,← mul_assoc,sq]

/-- [u²,v] = [u,v]² für u, v aus P₁. -/
theorem Five.first_square (h : Five G) {u v : G} (hu : u ∈ series G 1) (hv : v ∈ series G 1) :
    ⁅u^2,v⁆ = ⁅u,v⁆^2 := by
  rw [Fifth.square_bracket,commutatorElement_eq_one_iff_commute.mpr
    (h.third_first (br_first hu hv) hu).symm,one_mul]

/-- Die Jacobi-Gleichung für zwei Elemente aus P₁ und ein beliebiges. -/
theorem Five.third_jacobi (h : Five G) {u v : G} (hu : u ∈ series G 1) (hv : v ∈ series G 1)
    (g : G) : ⁅g,⁅u,v⁆⁆ = ⁅u,⁅g,v⁆⁆ * ⁅⁅g,u⁆,v⁆ := by
  have flip {i : ℕ} {a : G} (ha : a ∈ series G i) (b : G) : ⁅b,a⁆ ∈ series G (i+1) := by
    rw [← commutatorElement_inv]; exact inv_mem (br_mem ha b)
  have hc : ⁅g,u⁆ ∈ series G 2 := flip hu g
  have hd : ⁅g,v⁆ ∈ series G 2 := flip hv g
  have hx : ⁅u,v⁆ ∈ series G 2 := series_antitone (by decide : 2 ≤ 3) (br_first hu hv)
  have hp : ⁅u,⁅g,v⁆⁆ ∈ series G 4 := by
    rw [← commutatorElement_inv]; exact inv_mem (br_first hd hu)
  have hq : ⁅⁅g,u⁆,v⁆ ∈ series G 4 := br_first hc hv
  have eu : g*u*g⁻¹ = ⁅g,u⁆*u := by rw [commutatorElement_def]; group
  have ev : g*v*g⁻¹ = ⁅g,v⁆*v := by rw [commutatorElement_def]; group
  have h1 : ⁅u,⁅g,v⁆*v⁆ = ⁅u,⁅g,v⁆⁆ * ⁅u,v⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj,mul_assoc,mul_assoc,← mul_assoc ⁅g,v⁆,
      (h.commutative hd hx).eq,mul_inv_cancel_right]
  have h2 : ⁅⁅g,u⁆,⁅g,v⁆*v⁆ = ⁅⁅g,u⁆,v⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_eq_one_iff_commute.mpr (h.commutative hc hd),one_mul,
      ← (h.central hq ⁅g,v⁆).eq,mul_inv_cancel_right]
  have h3 : g*⁅u,v⁆*g⁻¹ = ⁅u,⁅g,v⁆⁆ * ⁅u,v⁆ * ⁅⁅g,u⁆,v⁆ := by
    rw [show g*⁅u,v⁆*g⁻¹ = ⁅g*u*g⁻¹,g*v*g⁻¹⁆ by simp [commutatorElement_def,mul_assoc],eu,ev,
      commutatorElement_mul_left_eq_conj_mul,h1,h2,
      (h.commutative hc (mul_mem (series_antitone (by decide : 2 ≤ 4) hp) hx)).eq,
      mul_inv_cancel_right]
  rw [commutatorElement_def g,h3,mul_assoc _ _ ⁅⁅g,u⁆,v⁆,← (h.central hq ⁅u,v⁆).eq,
    ← mul_assoc,mul_inv_cancel_right]

/-- Im flachen Fall ist die Kopplung [w,g²] = [g,[w,g]]. -/
theorem Pair.flat_second (h : Pair G) (hf : Flat G) {w : G} (hw : w ∈ series G 2) (g : G) :
    ⁅w,g^2⁆ = ⁅g,⁅w,g⁆⁆ := by
  rw [h.second_square hw,hf _ (br_mem hw g),one_mul]

/-- Im flachen Fall vertauschen die Quadrate der Frattinigruppe mit ihr. -/
theorem Pair.flat_first (h : Pair G) (hf : Flat G) {u v : G} (hu : u ∈ series G 1)
    (hv : v ∈ series G 1) : Commute (u^2) v := by
  apply commutatorElement_eq_one_iff_commute.mp
  rw [h.first_square hu hv]
  exact hf _ (br_first hu hv)

/-- Im flachen Fall sind die Kommutatoren der Quadrate aus P₁ mit G in P₄. -/
theorem Pair.flat_squares_radical (h : Pair G) (hf : Flat G) {u : G} (hu : u ∈ series G 1) :
    u^2 ∈ radical h.toFive := by
  rw [flat_mem_radical h hf (sq_mem hu)]
  intro g
  have hm : ⁅u,g⁆ ∈ series G 2 := br_mem hu g
  rw [Fifth.square_bracket]
  refine mul_mem ?_ (h.flat_square hf hm)
  rw [← commutatorElement_inv]
  exact inv_mem (br_first hm hu)

/-- N₀ vertauscht im flachen Fall mit P₁, sein Modul ist also einer über G/P₁. -/
theorem Pair.radical_first (h : Pair G) (hf : Flat G) {w u : G} (hw : w ∈ radical h.toFive)
    (hu : u ∈ series G 1) : Commute w u := by
  have key (g : G) : Commute w (g^2) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [h.flat_second hf hw.1]
    exact commutatorElement_eq_one_iff_commute.mpr (h.central (hw.2.2 g) g).symm
  have hle : series G 1 ≤ Subgroup.centralizer ({w} : Set G) := by
    rw [series_one_eq]
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨y,rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr (key y).eq.symm
  exact (Subgroup.mem_centralizer_singleton_iff.mp (hle hu)).symm

/-- In beiden Fällen wirkt P₁ trivial auf N₀. -/
theorem radical_first (h : Pair G) {w u : G} (hw : w ∈ radical h.toFive)
    (hu : u ∈ series G 1) : Commute w u :=
  (cyc_or_flat G).elim (fun hc => h.cyc_second_first hc hw.1 hu)
    (fun hf => h.radical_first hf hw hu)

end Gruppen2048.Fifth
