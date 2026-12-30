module

public import Gruppen2048.PcFrameTable

/-! Rechtsmultiplikation mit einer Bitmatrix als Permutation einer endlichen Liste
von Bitmatrizen. Ein berechenbares Zertifikat besteht aus der Permutation und ihrer
Umkehrung. Enthält die Familie die Identität, so ist die rechts multiplizierte
Abbildung injektiv. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Prüft, dass die Rechtsmultiplikation mit `u` die Liste `ms` gemäß `perm` permutiert,
wobei `inv` die Umkehrung von `perm` angibt. -/
def rightCheck (n : ℕ) (ms : List (List ℕ)) (u perm inv : List ℕ) : Bool :=
  (List.range n).all fun i =>
    decide (perm[i]! < n) && (inv[perm[i]!]! == i) &&
      (ms[perm[i]!]! == u.map (applyBits ms[i]!))

/-! ### Auswertung des Zertifikats -/

/-- Die drei Aussagen des Zertifikats an einer einzelnen Stelle. -/
theorem rightCheck_entry {n : ℕ} {ms : List (List ℕ)} {u perm inv : List ℕ}
    (hc : rightCheck n ms u perm inv = true) {i : ℕ} (hi : i < n) :
    perm[i]! < n ∧ inv[perm[i]!]! = i ∧
      ms[perm[i]!]! = u.map (applyBits ms[i]!) := by
  unfold rightCheck at hc
  have h : (decide (perm[i]! < n) && (inv[perm[i]!]! == i) &&
      (ms[perm[i]!]! == u.map (applyBits ms[i]!))) = true :=
    List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1, eq_of_beq h.1.2, eq_of_beq h.2⟩

/-- Ein gültiges Zertifikat liefert eine Permutation der Indizes, die die
Rechtsmultiplikation mit `u` auf der Familie beschreibt. -/
theorem rightCheck_perm {n d : ℕ} {ms : List (List ℕ)} {u perm inv : List ℕ}
    (hl : ms.length = n) (hv : ms.all (matrixValid d) = true) (hu : u.length = d)
    (hc : rightCheck n ms u perm inv = true) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i,
      (family d n ms i).comp (bitMap d u) = family d n ms (σ i) := by
  have he : ∀ i : Fin n, perm[i.val]! < n ∧ inv[perm[i.val]!]! = i.val ∧
      ms[perm[i.val]!]! = u.map (applyBits ms[i.val]!) :=
    fun i => rightCheck_entry hc i.isLt
  let p : Fin n → Fin n := fun i => ⟨perm[i.val]!, (he i).1⟩
  -- Die Umkehrliste liefert die Injektivität.
  have hp : Function.Injective p := by
    intro i j hij
    have hval : perm[i.val]! = perm[j.val]! := congrArg Fin.val hij
    apply Fin.ext
    calc i.val = inv[perm[i.val]!]! := (he i).2.1.symm
      _ = inv[perm[j.val]!]! := by rw [hval]
      _ = j.val := (he j).2.1
  -- Auf einer endlichen Menge folgt daraus die Bijektivität.
  have hb : Function.Bijective p := Finite.injective_iff_bijective.mp hp
  refine ⟨Equiv.ofBijective p hb, ?_⟩
  intro i
  have hs : Equiv.ofBijective p hb i = p i := by
    rfl
  rw [hs]
  have hi : i.val < ms.length := by
    rw [hl]
    exact i.isLt
  have hm : (ms[i.val]!).length = d :=
    (matrixValid_spec (matrixValid_entry hv hi)).1
  change (bitMap d ms[i.val]!).comp (bitMap d u) = bitMap d ms[perm[i.val]!]!
  rw [(he i).2.2]
  exact compose_cols hm hu

/-! ### Identität und Injektivität -/

/-- Die Zweierpotenzen als Spalten beschreiben die identische Abbildung. -/
theorem bitMap_ident (d : ℕ) :
    bitMap d ((List.range d).map (fun i => 2^i)) = LinearMap.id := by
  apply linearMap_ext_unit
  intro i
  rw [bitMap_unit, entry_map_range, LinearMap.id_apply]
  exact unpack_pow i

/-- Enthält eine Familie die Identität und wird sie durch Rechtsmultiplikation mit `U`
permutiert, so besitzt `U` ein Linksinverses in der Familie und ist injektiv. -/
theorem perm_injective {d n : ℕ} {A : Fin n → Vec d →ₗ[F] Vec d}
    {U : Vec d →ₗ[F] Vec d} (he : ∃ i, A i = LinearMap.id)
    (hs : ∃ σ : Equiv.Perm (Fin n), ∀ i, (A i).comp U = A (σ i)) :
    Function.Injective U := by
  obtain ⟨i, hi⟩ := he
  obtain ⟨σ, hσ⟩ := hs
  -- Das Urbild des Index der Identität liefert das Linksinverse.
  have hl : (A (σ.symm i)).comp U = LinearMap.id := by
    rw [hσ, Equiv.apply_symm_apply, hi]
  have hx : ∀ z : Vec d, A (σ.symm i) (U z) = z :=
    fun z => LinearMap.congr_fun hl z
  intro x y hxy
  calc x = A (σ.symm i) (U x) := (hx x).symm
    _ = A (σ.symm i) (U y) := by rw [hxy]
    _ = y := hx y

/-- Steht die Einheitsmatrix in der Liste, so folgt aus einem gültigen Zertifikat
unmittelbar die Injektivität der rechts multiplizierten Bitmatrix. -/
theorem rightCheck_injective {n d : ℕ} {ms : List (List ℕ)} {u perm inv : List ℕ}
    (hl : ms.length = n) (hv : ms.all (matrixValid d) = true) (hu : u.length = d)
    (hc : rightCheck n ms u perm inv = true) {k : ℕ} (hk : k < n)
    (hid : ms[k]! = (List.range d).map (fun i => 2^i)) :
    Function.Injective (bitMap d u) := by
  refine perm_injective (A := family d n ms) ⟨⟨k, hk⟩, ?_⟩
    (rightCheck_perm hl hv hu hc)
  change bitMap d ms[k]! = LinearMap.id
  rw [hid]
  exact bitMap_ident d

end Gruppen2048.PC.Plane
