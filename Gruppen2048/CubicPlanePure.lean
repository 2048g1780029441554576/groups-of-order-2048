module

public import Gruppen2048.CubicLineLaw

/-!
# Reine Tensoren mit zweidimensionalem Träger

Es seien `l` und `g` zwei Linearformen mit dualen Vektoren `z` und `w`.
Betrachtet werden Tensoren, deren erste Komponente in der von `l` und `g`
aufgespannten Ebene liegt und deren skalare Komponente verschwindet.
Das Tensorgesetz erzwingt dann Nullstellen der Koeffizienten
(`pure_vanish`) und in der Produktgestalt die Gleichheit der beiden
beteiligten Linearformen (`pure_equal`).
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-- Im Primkörper mit zwei Elementen ist jedes Element zu sich selbst invers. -/
theorem planeScalar_add_self (a : F) : a + a = 0 := by
  have h11 : (1 : F) + 1 = 0 := by
    rcases scalar_cases ((1 : F) + 1) with h | h
    · exact h
    · have h1 : (1 : F) = 0 := add_left_cancel (h.trans (add_zero (1 : F)).symm)
      exact h.trans h1
  rcases scalar_cases a with ha | ha
  · rw [ha, add_zero]
  · rw [ha, h11]

/-- Verschwindet die Summe zweier Skalare, so sind sie gleich. -/
theorem planeScalar_eq (a b : F) (h : a + b = 0) : a = b :=
  add_right_cancel (h.trans (planeScalar_add_self b).symm)

/-- Jeder Vektor ist zu sich selbst invers. -/
theorem planeVec_add_self (x : Vec d) : x + x = 0 :=
  funext fun i => planeScalar_add_self (x i)

/-- Algebraische Identität für die Polarform der Produktgestalt. Dabei stehen
`p, q, r, s` für die Werte von `l, g, b, c` an der ersten Stelle und die
gestrichenen Größen für die Werte an der zweiten Stelle. -/
theorem planeProduct_identity (p q r s p' q' r' s' : F) :
    p * q * (r' + s') + (q * p' + p * q') * (r + s) =
      (((q + q') * (r + r')) * p + ((p + p') * (s + s')) * q)
        - ((q * r) * p + (p * s) * q)
        - ((q' * r') * p + (p' * s') * q)
        + ((q * r) * p' + (p * s) * q') := by
  ring

/-- Ausgewertete erste Komponente eines Tensors mit Träger in der Ebene. -/
theorem planeLaw_fst_apply (l g : Covec d) (f h : Vec d → F) (t : TensorFn d)
    (htf : ∀ x, (t x).1 = (f x) • l + (h x) • g) (u v : Vec d) :
    (t u).1 v = f u * l v + h u * g v := by
  have e := congrArg (fun k : Covec d => k v) (htf u)
  first
    | exact e
    | simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using e

/-- Das Tensorgesetz in Koordinaten bezüglich `l` und `g`. -/
theorem planeLaw_expand (l g : Covec d) (f h : Vec d → F) (t : TensorFn d)
    (ht : tensorLaw t)
    (htf : ∀ x, (t x).1 = (f x) • l + (h x) • g)
    (hts : ∀ x, (t x).2 = 0) (x y : Vec d) :
    (f (x + y) * l x + h (x + y) * g x)
      - (f x * l x + h x * g x)
      - (f y * l x + h y * g x)
      + (f x * l y + h x * g y) = 0 := by
  have ev := planeLaw_fst_apply l g f h t htf
  have h1 : ((t (x + y)).2 - (t x).2 - (t y).2)
      + (((t (x + y)).1 x - (t x).1 x - (t y).1 x) + (t x).1 y) = 0 := ht x y
  rw [hts (x + y), hts x, hts y, ev (x + y) x, ev x x, ev y x, ev x y] at h1
  refine Eq.trans ?_ h1
  ring

/-- Diagonale Folgerung aus dem Tensorgesetz. -/
theorem planeLaw_diag (l g : Covec d) (f h : Vec d → F) (t : TensorFn d)
    (ht : tensorLaw t)
    (htf : ∀ x, (t x).1 = (f x) • l + (h x) • g)
    (hts : ∀ x, (t x).2 = 0) (hzero : t 0 = 0) (x : Vec d) :
    f x * l x + h x * g x = 0 := by
  -- Der Wert an der Stelle null verschwindet.
  have e0 : (t 0).1 x = 0 := by
    have e := congrArg (fun k : Target d => k.1 x) hzero
    exact e
  have h0 : f 0 * l x + h 0 * g x = 0 :=
    (planeLaw_fst_apply l g f h t htf 0 x).symm.trans e0
  have k := planeLaw_expand l g f h t ht htf hts x x
  rw [planeVec_add_self x, h0] at k
  calc
    f x * l x + h x * g x
        = -(0 - (f x * l x + h x * g x) - (f x * l x + h x * g x)
            + (f x * l x + h x * g x)) := by ring
    _ = 0 := by rw [k, neg_zero]

/-- Die Koeffizienten eines reinen Tensors verschwinden auf den Kernen der
jeweils anderen Linearform. -/
theorem pure_vanish (l g : Covec d) (z w : Vec d)
    (hz : l z = 1) (gz : g z = 0) (hw : l w = 0) (gw : g w = 1)
    (f h : Vec d → F) (t : TensorFn d) (ht : tensorLaw t)
    (htf : ∀ x, (t x).1 = (f x) • l + (h x) • g)
    (hts : ∀ x, (t x).2 = 0) (hzero : t 0 = 0) (x : Vec d) :
    (g x = 0 → f x = 0) ∧ (l x = 0 → h x = 0) := by
  have hdiag := planeLaw_diag l g f h t ht htf hts hzero x
  constructor
  · intro gx
    rcases scalar_cases (l x) with lx | lx
    · -- Beide Formen verschwinden: Auswertung gegen `z`.
      have k := planeLaw_expand l g f h t ht htf hts x z
      rw [lx, gx, hz, gz] at k
      refine Eq.trans ?_ k
      ring
    · -- Sonst genügt die Diagonale.
      rw [lx, gx] at hdiag
      refine Eq.trans ?_ hdiag
      ring
  · intro lx
    rcases scalar_cases (g x) with gx | gx
    · -- Beide Formen verschwinden: Auswertung gegen `w`.
      have k := planeLaw_expand l g f h t ht htf hts x w
      rw [lx, gx, hw, gw] at k
      refine Eq.trans ?_ k
      ring
    · -- Sonst genügt die Diagonale.
      rw [lx, gx] at hdiag
      refine Eq.trans ?_ hdiag
      ring

/-- Das vereinfachte Tensorgesetz für die Produktgestalt. -/
theorem planeProduct_law (l g b c : Covec d) (t : TensorFn d)
    (ht : tensorLaw t)
    (htf : ∀ x, (t x).1 = (g x * b x) • l + (l x * c x) • g)
    (hts : ∀ x, (t x).2 = 0) (x y : Vec d) :
    l x * g x * (b y + c y) + (g x * l y + l x * g y) * (b x + c x) = 0 := by
  have h1 : ((g (x + y) * b (x + y)) * l x + (l (x + y) * c (x + y)) * g x)
      - ((g x * b x) * l x + (l x * c x) * g x)
      - ((g y * b y) * l x + (l y * c y) * g x)
      + ((g x * b x) * l y + (l x * c x) * g y) = 0 :=
    planeLaw_expand l g (fun u => g u * b u) (fun u => l u * c u)
      t ht htf hts x y
  rw [map_add g x y, map_add b x y, map_add l x y, map_add c x y] at h1
  exact (planeProduct_identity (l x) (g x) (b x) (c x)
    (l y) (g y) (b y) (c y)).trans h1

/-- In der Produktgestalt stimmen die beiden Linearformen überein. -/
theorem pure_equal (l g : Covec d) (z w : Vec d)
    (hz : l z = 1) (gz : g z = 0) (hw : l w = 0) (gw : g w = 1)
    (b c : Covec d) (t : TensorFn d) (ht : tensorLaw t)
    (htf : ∀ x, (t x).1 = (g x * b x) • l + (l x * c x) • g)
    (hts : ∀ x, (t x).2 = 0) : b = c := by
  have key := planeProduct_law l g b c t ht htf hts
  -- Übereinstimmung an der Stelle `z`.
  have hzbc : b z + c z = 0 := by
    have h1 := key z w
    rw [hz, gz, hw, gw] at h1
    refine Eq.trans ?_ h1
    ring
  -- Übereinstimmung an der Stelle `w`.
  have hwbc : b w + c w = 0 := by
    have h1 := key w z
    rw [hw, gw, hz, gz] at h1
    refine Eq.trans ?_ h1
    ring
  have hsum : b z + b w + (c z + c w) = 0 := by
    calc
      b z + b w + (c z + c w) = (b z + c z) + (b w + c w) := by ring
      _ = 0 := by rw [hzbc, hwbc, add_zero]
  -- Die Stelle `z + w` liefert die Gleichheit für beliebige Vektoren.
  apply LinearMap.ext
  intro y
  apply planeScalar_eq
  have h1 := key (z + w) y
  rw [map_add l z w, map_add g z w, map_add b z w, map_add c z w,
    hz, hw, gz, gw, hsum] at h1
  refine Eq.trans ?_ h1
  ring

end Gruppen2048.Binary.Third
