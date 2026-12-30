module

public import Gruppen2048.Forms
public import Gruppen2048.Span

/-!
# Charakterisierung der binären quadratischen Abbildungen

Aus den Werten auf Einheitsvektoren und der Polarform auf Paaren von
Einheitsvektoren gewinnt man zuerst eine beliebige Koeffizientenmatrix.
Die Additivität der Polarform macht die Rekonstruktion auf dem ganzen
Raum eindeutig. Erst die Voraussetzung, dass die Werte den Zielraum
erzeugen, liefert die lineare Unabhängigkeit der Zeilen.
-/

@[expose] public section

namespace Gruppen2048.Binary

variable {d k : ℕ}

def pol (q : Vec d → Vec k) (x y : Vec d) : Vec k :=
  q (x + y) - q x - q y

private theorem pol_symm (q : Vec d → Vec k) (x y : Vec d) :
    pol q x y = pol q y x := by
  rw [pol, pol, add_comm x y, sub_right_comm]

/-- Für die Rekonstruktion ist noch keine Rangbedingung erforderlich. -/
def bil (a : Pair d → Vec k) (x y : Vec d) : Vec k :=
  ∑ p : Pair d, (x p.val.1 * y p.val.2) • a p

def diag (a : Pair d → Vec k) (x : Vec d) : Vec k := bil a x x

private theorem bil_left (a : Pair d → Vec k) (x y z : Vec d) :
    bil a (x + y) z = bil a x z + bil a y z := by
  simp only [bil, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]

private theorem bil_right (a : Pair d → Vec k) (x y z : Vec d) :
    bil a x (y + z) = bil a x y + bil a x z := by
  simp only [bil, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

theorem pol_diag (a : Pair d → Vec k) (x y : Vec d) :
    pol (diag a) x y = bil a x y + bil a y x := by
  rw [pol, diag, diag, diag, bil_left, bil_right, bil_right, sub_right_comm,
    ← add_assoc, add_sub_cancel_right, add_assoc, add_sub_cancel_left]

theorem pol_diag_add (a : Pair d → Vec k) (x y z : Vec d) :
    pol (diag a) (x + y) z = pol (diag a) x z + pol (diag a) y z := by
  rw [pol_diag, pol_diag, pol_diag, bil_left, bil_right, add_add_add_comm]

theorem quad_zero (s : Family d k) : quad s 0 = 0 := by
  simp [quad, cross]

/-- Die Polarform einer Koeffizientenfamilie ist im ersten Argument additiv. -/
theorem quad_polar (s : Family d k) (x y z : Vec d) :
    quad s (x + y + z) - quad s (x + y) - quad s z =
      (quad s (x + z) - quad s x - quad s z) + (quad s (y + z) - quad s y - quad s z) :=
  pol_diag_add (coeff s) x y z

def unit (i : Fin d) : Vec d := fun j ↦ if i = j then 1 else 0

/-- Über dem Zweierkörper ist jeder Vektor eine Summe von Einheitsvektoren. -/
private theorem from_units (P : Vec d → Prop) (h0 : P 0) (he : ∀ i, P (unit i))
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : Vec d) : P x := by
  have hx : (∑ i, x i • unit i) = x := by
    funext j
    rw [Finset.sum_apply, Fintype.sum_eq_single j]
    · simp [unit]
    · intro i hij
      simp [unit, hij]
  rw [← hx]
  refine Finset.sum_induction _ P hadd h0 ?_
  intro i _
  have hb : ∀ r : F, r = 0 ∨ r = 1 := by decide
  rcases hb (x i) with h | h
  · rw [h, zero_smul]
    exact h0
  · rw [h, one_smul]
    exact he i

/-- Zwei Funktionen mit additiver Polarform sind gleich, sobald sie bei Null,
auf der Basis und in der Polarform auf Basispaaren übereinstimmen. -/
private theorem eq_of_basis (f g : Vec d → Vec k) (h0 : f 0 = g 0)
    (hf : ∀ x y z, pol f (x + y) z = pol f x z + pol f y z)
    (hg : ∀ x y z, pol g (x + y) z = pol g x z + pol g y z)
    (he : ∀ i, f (unit i) = g (unit i))
    (hp : ∀ i j, pol f (unit i) (unit j) = pol g (unit i) (unit j)) :
    f = g := by
  have extend (z : Vec d) (hz : ∀ i, pol f (unit i) z = pol g (unit i) z) :
      ∀ x, pol f x z = pol g x z := by
    refine from_units (fun x ↦ pol f x z = pol g x z) ?_ hz ?_
    · simp [pol, h0]
    · intro x y hx hy
      rw [hf, hg, hx, hy]
  have hpol (x y : Vec d) : pol f x y = pol g x y := by
    refine extend y ?_ x
    intro i
    rw [pol_symm f, pol_symm g]
    exact extend (unit i) (fun j ↦ hp j i) y
  funext x
  refine from_units (fun t ↦ f t = g t) h0 he ?_ x
  intro u v hu hv
  have h := hpol u v
  rwa [pol, pol, hu, hv, sub_left_inj, sub_left_inj] at h

theorem bil_unit_le (a : Pair d → Vec k) (i j : Fin d) (h : i ≤ j) :
    bil a (unit i) (unit j) = a ⟨(i, j), h⟩ := by
  rw [bil, Fintype.sum_eq_single (⟨(i, j), h⟩ : Pair d)]
  · simp [unit]
  · intro p hp
    by_cases hi : i = p.val.1
    · have hj : j ≠ p.val.2 := fun hj ↦ hp (Subtype.ext (Prod.ext hi.symm hj.symm))
      simp [unit, hj]
    · simp [unit, hi]

theorem bil_unit_gt (a : Pair d → Vec k) (i j : Fin d) (h : j < i) :
    bil a (unit i) (unit j) = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  by_cases hi : i = p.val.1
  · have hj : j ≠ p.val.2 := by
      intro hj
      exact h.not_ge (by rw [hi, hj]; exact p.property)
    simp [unit, hj]
  · simp [unit, hi]

def columns (q : Vec d → Vec k) (p : Pair d) : Vec k :=
  let i := p.val.1
  let j := p.val.2
  if i = j then q (unit i) else pol q (unit i) (unit j)

theorem reconstruct (q : Vec d → Vec k) (h0 : q 0 = 0)
    (hpol : ∀ x y z, pol q (x + y) z = pol q x z + pol q y z) :
    diag (columns q) = q := by
  have hz : diag (columns q) 0 = q 0 := by simp [diag, bil, h0]
  have he (i : Fin d) : diag (columns q) (unit i) = q (unit i) := by
    rw [diag, bil_unit_le _ i i le_rfl]
    simp [columns]
  have hlt (i j : Fin d) (h : i < j) :
      pol (diag (columns q)) (unit i) (unit j) = pol q (unit i) (unit j) := by
    rw [pol_diag, bil_unit_le _ i j h.le, bil_unit_gt _ j i h, add_zero]
    simp [columns, h.ne]
  refine eq_of_basis _ _ hz (pol_diag_add _) hpol he ?_
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt _ _ h
  · have hd : unit i + unit i = 0 := by
      funext t
      change unit i t + unit i t = 0
      rw [← two_smul ℕ, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [pol, pol, hd, hz, he]
  · rw [pol_symm, pol_symm q]
    exact hlt _ _ h

/-- Alle Funktionswerte liegen im Bild der Matrix. Wenn sie die additive
Gruppe erzeugen, ist die Matrix surjektiv und besitzt vollen Zeilenrang. -/
private theorem independent_of_span (a : Pair d → Vec k)
    (hs : AddSubgroup.closure (Set.range (diag a)) = ⊤) :
    LinearIndependent F (fun i : Fin k ↦ fun p : Pair d ↦ a p i) := by
  let M : Matrix (Fin k) (Pair d) F := Matrix.of fun i p ↦ a p i
  have hr : AddSubgroup.closure (Set.range (diag a)) ≤ M.mulVecLin.range.toAddSubgroup := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    refine ⟨fun p ↦ x p.val.1 * x p.val.2, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_eq_sum]
    simp only [op_smul_eq_smul]
    rfl
  rw [hs] at hr
  have hsurj : Function.Surjective M.mulVec := fun y ↦ hr (AddSubgroup.mem_top y)
  change LinearIndependent F M.row
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Matrix.finrank_span_range_row]
  exact (Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj).symm

/-- Jede normierte Abbildung mit additiver Polarform, deren Werte den
Zielraum erzeugen, entsteht aus einer Familie unabhängiger Zeilen. -/
theorem quad_complete {d k : ℕ} (q : Vec d → Vec k) (h0 : q 0 = 0)
    (hpol : ∀ x y z, q (x + y + z) - q (x + y) - q z =
      (q (x + z) - q x - q z) + (q (y + z) - q y - q z))
    (hs : AddSubgroup.closure (Set.range q) = ⊤) :
    ∃ s : Family d k, quad s = q := by
  have h := reconstruct q h0 hpol
  have hspan : AddSubgroup.closure (Set.range (diag (columns q))) = ⊤ := by rw [h, hs]
  exact ⟨⟨_, independent_of_span (columns q) hspan⟩, h⟩

/-- Die drei Bedingungen charakterisieren genau die Abbildungen mit einer
eindeutigen Darstellung durch eine Familie unabhängiger Zeilen. -/
theorem quad_existsUnique_iff (q : Vec d → Vec k) :
    (∃! s : Family d k, quad s = q) ↔
      q 0 = 0 ∧
      (∀ x y z, q (x + y + z) - q (x + y) - q z =
        (q (x + z) - q x - q z) + (q (y + z) - q y - q z)) ∧
      AddSubgroup.closure (Set.range q) = ⊤ := by
  constructor
  · rintro ⟨s, rfl, _⟩
    exact ⟨quad_zero s, quad_polar s, quad_span s⟩
  · rintro ⟨h0, hpol, hs⟩
    obtain ⟨s, h⟩ := quad_complete q h0 hpol hs
    exact ⟨s, h, fun t ht ↦ quad_injective (ht.trans h.symm)⟩

end Gruppen2048.Binary
