module

public import Gruppen2048.FifthFlat

/-!
# Notwendige Bedingungen an den Kern G/N₀

Sei c ∈ P₂ außerhalb N₀. Gelesen in Q = G/N₀ (Schichten d, e, 1) sagen die
Sätze: Im zyklischen Fall ist der Kommutator P₁ × V → ⟨c⟩ das Produkt aus der
Quadratabbildung und β(x) = [c,x], und β(x) = 1 erzwingt x⁴ = 1 in Q. Im flachen
Fall sind alle Quadrate von P₁ in Q trivial, und der Kommutator hat höchstens
Rang zwei. Damit scheiden fast alle Gruppen vom Profil [d,e,1] früh aus.
-/

@[expose] public section

namespace Gruppen2048.Fifth

open scoped commutatorElement
open LastPair ThirdSingle Chain

variable {G : Type} [Group G]

/-- Außerhalb N₀ hängt [u,x] modulo P₄ nicht vom gewählten Element ab. -/
theorem same_bracket (h : Pair G) (hi : (radical h.toFive).relIndex (series G 2) = 2) {u c : G}
    (hu : u ∈ series G 2) (hc : c ∈ series G 2) (hu' : u ∉ radical h.toFive) (hc' : c ∉ radical h.toFive) (x : G) :
    ⁅u,x⁆ ∈ series G 4 ↔ ⁅c,x⁆ ∈ series G 4 := by
  have hm := (mul_mem_of_index hi hu hc hu' hc').2.2 x
  rw [mul_bracket] at hm
  have hn : (series G 4).Normal := inferInstance
  constructor
  · intro hh
    have := ((series G 4).mul_mem_cancel_right hh).mp hm
    have h2 := hn.conj_mem _ this u⁻¹
    simpa [mul_assoc] using h2
  · exact fun hh => ((series G 4).mul_mem_cancel_left (hn.conj_mem _ hh u)).mp hm

/-- Zyklischer Fall: Der Kommutator mit P₁ ist Quadrat mal β. -/
theorem Pair.cyc_rule (h : Pair G) (hy : Cyc G) {c w : G} (hc : c ∈ series G 2)
    (hc' : c ∉ radical h.toFive) (hw : w ∈ series G 1) (x : G) :
    ⁅w,x⁆ ∈ radical h.toFive ↔ w^2 ∈ radical h.toFive ∨ ⁅c,x⁆ ∈ series G 4 := by
  have hk : ⁅w,x⁆ ∈ series G 2 := br_mem hw x
  have h4 : ⁅w,⁅w,x⁆⁆ = 1 :=
    commutatorElement_eq_one_iff_commute.mpr (h.cyc_second_first hy hk hw).symm
  rw [cyc_mem_radical h hy hk]
  have e : ⁅w^2,x⁆ = ⁅w,x⁆^2 := by rw [Fifth.square_bracket,h4,one_mul]
  rw [← e]
  by_cases hs : w^2 ∈ radical h.toFive
  · exact ⟨fun _ => .inl hs,fun _ => hs.2.2 x⟩
  · rw [same_bracket h (cyc_index h hy) (sq_mem hw) hc hs hc' x]
    exact ⟨.inr,fun hh => hh.resolve_left hs⟩

/-- Zyklischer Fall: Wo β nicht verschwindet, ist x⁴ in Q trivial. -/
theorem Pair.cyc_power (h : Pair G) (hy : Cyc G) {c : G} (hc : c ∈ series G 2)
    (hc' : c ∉ radical h.toFive) {x : G} (hx : ⁅c,x⁆ ∉ series G 4) : (x^2)^2 ∈ radical h.toFive := by
  have hw : x^2 ∈ series G 1 := by rw [series_one_eq]; exact Subgroup.subset_closure ⟨x,rfl⟩
  have h1 : ⁅x^2,x⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr ((Commute.refl x).pow_left 2)
  exact ((h.cyc_rule hy hc hc' hw x).mp (by rw [h1]; exact one_mem _)).resolve_right hx

/-- Flacher Fall: [w,x²] liest den Kommutator [w,x] und β(x) aus. -/
theorem Pair.flat_cross (h : Pair G) (hf : Flat G) (hi : (radical h.toFive).relIndex (series G 2) = 2)
    {c w : G} (hc : c ∈ series G 2) (hc' : c ∉ radical h.toFive) (hw : w ∈ series G 1) (x : G) :
    ⁅w,x^2⁆ ∈ series G 4 ↔ ⁅w,x⁆ ∈ radical h.toFive ∨ ⁅c,x⁆ ∈ series G 4 := by
  have hk : ⁅w,x⁆ ∈ series G 2 := br_mem hw x
  have e : ⁅w,x^2⁆ = ⁅w,x⁆^2 * ⁅⁅w,x⁆⁻¹,x⁆ := by
    rw [bracket_square_right]; simp [commutatorElement_def, sq, mul_assoc]
  have hinv : ⁅w,x⁆⁻¹ ∈ radical h.toFive ↔ ⁅w,x⁆ ∈ radical h.toFive := inv_mem_iff
  rw [e,(series G 4).mul_mem_cancel_left (h.flat_square hf hk)]
  by_cases hs : ⁅w,x⁆ ∈ radical h.toFive
  · exact ⟨fun _ => .inl hs,fun _ => (hinv.mpr hs).2.2 x⟩
  · rw [same_bracket h hi (inv_mem hk) hc (fun hh => hs (hinv.mp hh)) hc' x]
    exact ⟨.inr,fun hh => hh.resolve_left hs⟩

/-- Flacher Fall: Vertauscht x mit P₃ und u mit c, so ist [x,u] in Q trivial,
sofern c nicht mit ganz P₁ vertauscht. -/
theorem Pair.flat_rank (h : Pair G) (hi : (radical h.toFive).relIndex (series G 2) = 2)
    {c u v x : G} (hc : c ∈ series G 2) (hc' : c ∉ radical h.toFive) (hu : u ∈ series G 1)
    (hv : v ∈ series G 1) (hcv : ¬ Commute c v) (hcu : Commute c u) (hx : ∀ t ∈ series G 3, Commute x t) :
    ⁅x,u⁆ ∈ radical h.toFive := by
  have flip (a : G) (ha : a ∈ series G 1) : ⁅x,a⁆ ∈ series G 2 := by
    rw [← commutatorElement_inv]; exact inv_mem (br_mem ha x)
  -- außerhalb N₀ vertauschen dieselben Elemente von P₁
  have same (k a : G) (hk : k ∈ series G 2) (hk' : k ∉ radical h.toFive) (ha : a ∈ series G 1) :
      Commute k a ↔ Commute c a := by
    have hm := Fifth.radical_first h (mul_mem_of_index hi hk hc hk' hc') ha
    constructor
    · intro hh; have := hh.inv_left.mul_left hm; rwa [inv_mul_cancel_left] at this
    · intro hh; have := hm.mul_left hh.inv_left; rwa [mul_inv_cancel_right] at this
  by_contra hn
  have hj := h.third_jacobi hu hv x
  rw [commutatorElement_eq_one_iff_commute.mpr (hx _ (br_first hu hv))] at hj
  have h1 : ⁅u,⁅x,v⁆⁆ = 1 := by
    apply commutatorElement_eq_one_iff_commute.mpr
    by_cases hs : ⁅x,v⁆ ∈ radical h.toFive
    · exact (Fifth.radical_first h hs hu).symm
    · exact ((same _ u (flip v hv) hs hu).mpr hcu).symm
  rw [h1,one_mul] at hj
  exact hcv ((same _ v (flip u hu) hn hv).mp (commutatorElement_eq_one_iff_commute.mp hj.symm))

/-- Flacher Fall: c vertauscht nicht mit ganz P₁. -/
theorem Pair.flat_apart (h : Pair G) (hf : Flat G)
    {c : G} (hc : c ∈ series G 2) (hc' : c ∉ radical h.toFive) : ∃ v ∈ series G 1, ¬ Commute c v := by
  obtain ⟨t,ht,g,hg⟩ := h.flat_bracket hf
  have ht4 : t ∉ series G 4 := fun hh => hg (commutatorElement_eq_one_iff_commute.mpr (h.central hh g))
  rw [flat_mem_radical h hf hc] at hc'
  push Not at hc'
  obtain ⟨y,hy⟩ := hc'
  -- jedes [c,x] außerhalb P₄ verhält sich wie t
  have like (x : G) (hx : ⁅c,x⁆ ∉ series G 4) (z : G) : Commute ⁅c,x⁆ z ↔ Commute t z := by
    have hm := h.central (mul_mem_of_index h.three (br_mem hc x) ht hx ht4) z
    constructor
    · intro hh; have := hh.inv_left.mul_left hm; rwa [inv_mul_cancel_left] at this
    · intro hh; have := hm.mul_left hh.inv_left; rwa [mul_inv_cancel_right] at this
  have hgt : ¬ Commute t g := fun hh => hg (commutatorElement_eq_one_iff_commute.mpr hh)
  have fin (x : G) (hx : ⁅c,x⁆ ∉ series G 4) (hz : ¬ Commute t x) : ∃ v ∈ series G 1, ¬ Commute c v := by
    refine ⟨x^2,by rw [series_one_eq]; exact Subgroup.subset_closure ⟨x,rfl⟩,fun hh => hz ?_⟩
    have := h.flat_second hf hc x
    rw [commutatorElement_eq_one_iff_commute.mpr hh] at this
    exact ((like x hx x).mp (commutatorElement_eq_one_iff_commute.mp this.symm).symm)
  by_cases h1 : Commute t y
  · by_cases h2 : ⁅c,g⁆ ∈ series G 4
    · refine fin (g*y) (fun hh => hy ?_) (fun hh => hgt ?_)
      · have e : ⁅c,g*y⁆ = ⁅c,g⁆ * (g*⁅c,y⁆*g⁻¹) := by simp [commutatorElement_def, mul_assoc]
        rw [e,(series G 4).mul_mem_cancel_left h2] at hh
        have := (inferInstance : (series G 4).Normal).conj_mem _ hh g⁻¹
        simpa [mul_assoc] using this
      · have := hh.mul_right h1.inv_right; rwa [mul_inv_cancel_right] at this
    · exact fin g h2 hgt
  · exact fin y hy h1

end Gruppen2048.Fifth
