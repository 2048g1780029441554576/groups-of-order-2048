module

public import Gruppen2048.PcSpaceLiftBits

/-!
# Spalten des Schnittsystems in Bitdarstellung

Das Bild eines Einheitstupels unter `liftSystem` wird blockweise berechnet.
Der obere Block enthält die Projektion der Spalte, der untere Block die
Abweichung von der Verträglichkeit mit den beiden Basiswechseln.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Das Einheitstupel trägt an seiner ausgezeichneten Stelle den Einheitsvektor. -/
theorem block_unit_self {d k : ℕ} (j : Fin k) (s : Fin d) :
    liftUnit j s j = unit s := by
  simp [liftUnit]

/-- An allen anderen Stellen verschwindet das Einheitstupel. -/
theorem block_unit_other {d k : ℕ} {i j : Fin k} (h : i ≠ j) (s : Fin d) :
    liftUnit j s i = 0 := by
  simp [liftUnit, h]

/-- In Charakteristik 2 beschreibt XOR auch die Differenz zweier Vektoren. -/
theorem unpack_xor_sub (n x y : ℕ) :
    unpack n (x ^^^ y) = unpack n x - unpack n y := by
  funext i
  rw [Pi.sub_apply, unpack, unpack, unpack, Nat.testBit_xor]
  cases x.testBit i.val <;> cases y.testBit i.val <;> decide

/-- Der obere Block: die Projektion der Spalten eines Einheitstupels. -/
theorem block_upper {d : ℕ} {p : List ℕ} {π : Vec d →ₗ[F] Vec 3}
    (hp : ∀ i : Fin d, π (unit i) = unpack 3 p[i.val]!)
    (g : BasisChange d) (b : BasisChange 3) (j : Fin 3) (s : Fin d) (i : Fin 3) :
    (liftSystem π g b (liftUnit j s)).1 i =
      unpack 3 (if i.val = j.val then p[s.val]! else 0) := by
  rw [liftSystem_fst]
  by_cases h : i = j
  · subst h
    rw [block_unit_self, if_pos rfl]
    exact hp s
  · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    rw [block_unit_other h, if_neg hv, map_zero, unpack_zero]

/-- Der untere Block: die Abweichung von der Verträglichkeit für ein Einheitstupel. -/
theorem block_lower {d : ℕ} {g : BasisChange d} {b : BasisChange 3} {c t : List ℕ}
    (π : Vec d →ₗ[F] Vec 3) (hc : Encodes g c) (ht : Encodes b t)
    (j : Fin 3) (s : Fin d) (i : Fin 3) :
    (liftSystem π g b (liftUnit j s)).2 i =
      unpack d ((if i.val = j.val then c[s.val]! else 0) ^^^
        (if (t[i.val]!).testBit j.val then 2^s.val else 0)) := by
  obtain ⟨_, _, hcu⟩ := hc
  obtain ⟨_, _, htu⟩ := ht
  -- In der Summe bleibt nur der Summand an der Stelle j übrig.
  have hs : ∑ m : Fin 3, (b (unit i)) m • liftUnit j s m =
      (b (unit i)) j • (unit s : Vec d) := by
    rw [Finset.sum_eq_single j]
    · rw [block_unit_self]
    · intro m _ hm
      rw [block_unit_other hm, smul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  -- Der verbleibende Koeffizient ist ein Bit der i-ten Spalte von b.
  have he : (b (unit i)) j • (unit s : Vec d) =
      unpack d (if (t[i.val]!).testBit j.val then 2^s.val else 0) := by
    rw [htu i]
    change (if (t[i.val]!).testBit j.val then (1 : F) else 0) • (unit s : Vec d) = _
    by_cases hb : (t[i.val]!).testBit j.val = true
    · rw [if_pos hb, if_pos hb, one_smul]
      exact (unpack_pow s).symm
    · rw [if_neg hb, if_neg hb, zero_smul, unpack_zero]
  -- Das Bild unter g ist die s-te Spalte von g oder null.
  have hg : g (liftUnit j s i) =
      unpack d (if i.val = j.val then c[s.val]! else 0) := by
    by_cases h : i = j
    · subst h
      rw [block_unit_self, if_pos rfl]
      exact hcu s
    · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
      rw [block_unit_other h, if_neg hv, map_zero, unpack_zero]
  rw [liftSystem_snd, hs, he, hg]
  exact (unpack_xor_sub d _ _).symm

end Gruppen2048.Binary.Space
