module

public import Gruppen2048.CubicBase

/-! Die quadratische Obstruktion einer kubischen Abbildung. Sie verschwindet
auf trilinearen Rändern. Umgekehrt ist eine geordnete trilineare Abbildung
mit verschwindender Obstruktion auf allen Einheitsvektoren null. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d h : ℕ}

/-- Kürzung der doppelt auftretenden Terme in der Obstruktion eines Randes. -/
theorem obstruction_cancel (a b p q r s u : Vec h) :
    (a + u + p + b) + (b + q + p + r) + (r + q + s + a) = u + s := by
  calc
    (a + u + p + b) + (b + q + p + r) + (r + q + s + a)
        = (u + s) + (a + a) + (b + b) + (p + p) + (q + q) + (r + r) := by abel
    _ = u + s := by
      rw [twice a, twice b, twice p, twice q, twice r]
      simp only [add_zero]

/-- Die Obstruktion eines Randes hängt nur von den Werten der Kokette
an der Null ab. -/
theorem obstruction_delta (c : Cochain d h) (x y : Vec d) :
    obstruction (delta c) x y = c 0 y + c y 0 := by
  have hx : x + x = 0 := twice x
  have hxy : y + x = x + y := add_comm y x
  simp only [obstruction, delta, hx, hxy]
  exact obstruction_cancel _ _ _ _ _ _ _

/-- Derselbe Ausdruck ist ein einzelner Wert des Randes. -/
theorem delta_mid_zero (c : Cochain d h) (y : Vec d) :
    delta c y 0 y = c 0 y + c y 0 := by
  simp only [delta, add_zero, zero_add]
  calc
    c y 0 + c y y + c y y + c 0 y
        = (c 0 y + c y 0) + (c y y + c y y) := by abel
    _ = c 0 y + c y 0 := by rw [twice (c y y), add_zero]

/-- Auf trilinearen Rändern verschwindet die Obstruktion. -/
theorem Boundary.vanish {f : Cubic d h} (hf : Boundary f) (ht : IsTri f)
    (x y : Vec d) : obstruction f x y = 0 := by
  obtain ⟨c, rfl⟩ := hf
  -- Additivität im mittleren Argument erzwingt den Wert null.
  have h0 := ht.mid y 0 0 y
  rw [add_zero (0 : Vec d), twice (delta c y 0 y)] at h0
  rw [obstruction_delta, ← delta_mid_zero]
  exact h0

/-- Der Diagonalfall: drei gleiche Argumente. -/
theorem diagonal_zero {f : Cubic d h}
    (hz : ∀ x y, obstruction f x y = 0) (x : Vec d) : f x x x = 0 := by
  have h1 := hz x x
  unfold obstruction at h1
  rw [twice (f x x x), zero_add] at h1
  exact h1

/-- Die ersten beiden Indizes sind gleich, der dritte ist größer. -/
theorem Ordered.coeff_left {f : Cubic d h} (ho : Ordered f)
    (hz : ∀ x y, obstruction f x y = 0) {i k : Fin d} (hik : i < k) :
    f (unit i) (unit i) (unit k) = 0 := by
  have h1 := hz (unit i) (unit k)
  have h2 : f (unit i) (unit k) (unit i) = 0 :=
    ho i k i (fun q => lt_irrefl _ (lt_of_lt_of_le hik q.2))
  have h3 : f (unit k) (unit i) (unit i) = 0 :=
    ho k i i (fun q => lt_irrefl _ (lt_of_lt_of_le hik q.1))
  unfold obstruction at h1
  rw [h2, h3, add_zero, add_zero] at h1
  exact h1

/-- Die letzten beiden Indizes sind gleich, der erste ist kleiner. -/
theorem Ordered.coeff_right {f : Cubic d h} (ho : Ordered f)
    (hz : ∀ x y, obstruction f x y = 0) {i j : Fin d} (hij : i < j) :
    f (unit i) (unit j) (unit j) = 0 := by
  have h1 := hz (unit j) (unit i)
  have h2 : f (unit j) (unit j) (unit i) = 0 :=
    ho j j i (fun q => lt_irrefl _ (lt_of_lt_of_le hij q.2))
  have h3 : f (unit j) (unit i) (unit j) = 0 :=
    ho j i j (fun q => lt_irrefl _ (lt_of_lt_of_le hij q.1))
  unfold obstruction at h1
  rw [h2, h3, zero_add, zero_add] at h1
  exact h1

/-- Drei verschiedene geordnete Indizes: Polarisierung der Obstruktion
in der Summe der ersten beiden Einheitsvektoren. -/
theorem Ordered.coeff_distinct {f : Cubic d h} (ho : Ordered f) (ht : IsTri f)
    (hz : ∀ x y, obstruction f x y = 0) {i j k : Fin d}
    (hij : i < j) (hjk : j < k) :
    f (unit i) (unit j) (unit k) = 0 := by
  have hik : i < k := lt_trans hij hjk
  have no : ∀ {a b : Fin d}, a < b → b ≤ a → False :=
    fun u v => lt_irrefl _ (lt_of_lt_of_le u v)
  -- Unvermischte Terme verschwinden nach dem Fall zweier gleicher Indizes.
  have hiik : f (unit i) (unit i) (unit k) = 0 := ho.coeff_left hz hik
  have hjjk : f (unit j) (unit j) (unit k) = 0 := ho.coeff_left hz hjk
  -- Alle übrigen Terme sind nicht geordnet.
  have hjik : f (unit j) (unit i) (unit k) = 0 := ho j i k (fun q => no hij q.1)
  have hiki : f (unit i) (unit k) (unit i) = 0 := ho i k i (fun q => no hik q.2)
  have hikj : f (unit i) (unit k) (unit j) = 0 := ho i k j (fun q => no hjk q.2)
  have hjki : f (unit j) (unit k) (unit i) = 0 := ho j k i (fun q => no hik q.2)
  have hjkj : f (unit j) (unit k) (unit j) = 0 := ho j k j (fun q => no hjk q.2)
  have hkii : f (unit k) (unit i) (unit i) = 0 := ho k i i (fun q => no hik q.1)
  have hkij : f (unit k) (unit i) (unit j) = 0 := ho k i j (fun q => no hik q.1)
  have hkji : f (unit k) (unit j) (unit i) = 0 := ho k j i (fun q => no hjk q.1)
  have hkjj : f (unit k) (unit j) (unit j) = 0 := ho k j j (fun q => no hjk q.1)
  have h1 := hz (unit i + unit j) (unit k)
  simp only [obstruction, ht.left, ht.mid, ht.right, hiik, hjjk, hjik, hiki,
    hikj, hjki, hjkj, hkii, hkij, hkji, hkjj, add_zero, zero_add] at h1
  exact h1

/-- Eine geordnete trilineare Abbildung mit verschwindender Obstruktion
hat nur verschwindende Koeffizienten. -/
theorem Ordered.coeff_zero {f : Cubic d h} (ho : Ordered f) (ht : IsTri f)
    (hz : ∀ x y, obstruction f x y = 0) (i j k : Fin d) :
    f (unit i) (unit j) (unit k) = 0 := by
  by_cases hord : i ≤ j ∧ j ≤ k
  · obtain ⟨hij, hjk⟩ := hord
    rcases eq_or_lt_of_le hij with eij | lij
    · rcases eq_or_lt_of_le hjk with ejk | ljk
      · -- Alle drei Indizes stimmen überein.
        rw [← ejk, ← eij]
        exact diagonal_zero hz (unit i)
      · -- Nur die ersten beiden Indizes stimmen überein.
        rw [← eij]
        exact ho.coeff_left hz (lt_of_le_of_lt hij ljk)
    · rcases eq_or_lt_of_le hjk with ejk | ljk
      · -- Nur die letzten beiden Indizes stimmen überein.
        rw [← ejk]
        exact ho.coeff_right hz lij
      · -- Die Indizes sind paarweise verschieden.
        exact ho.coeff_distinct ht hz lij ljk
  · exact ho i j k hord

end Gruppen2048.Binary.Third
