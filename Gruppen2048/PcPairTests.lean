module

public import Gruppen2048.PcPairImages
public import Gruppen2048.PcLiftLow
public import Gruppen2048.PcSymbolic

/-!
Symbolische Tests für Paare von Erweiterungen. Ein Bitvektor `w` enthält ab
Position `u` die Bits der Zielerweiterung und ab Position `v` die Bits der
Quellerweiterung. Erfüllt `w` alle symbolischen Relationen, so liefern die
ausgewerteten Bilder ein Paarmodell.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

open Extension

/-- Modulo `2 ^ n` bleibt vom Wert eines Symbols nur der Grundanteil. -/
theorem sym_value_mod_base {y : Sym} {n : ℕ} (h : y.base < 2 ^ n) (bits : ℕ) :
    y.value n bits % 2 ^ n = y.base := by
  rw [Sym.value, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

/-- Die ausgewerteten Bilder reduzieren sich modulo `2 ^ n` auf die Grundanteile. -/
theorem values_mod_base {n : ℕ} {ys : List Sym} (hx : ∀ y ∈ ys, y.base < 2 ^ n)
    (bits : ℕ) :
    (Tests.values n bits ys).map (· % 2 ^ n) = ys.map Sym.base := by
  rw [Tests.values, List.map_map]
  exact List.map_congr_left fun y hy => sym_value_mod_base (hx y hy) bits

/-- Die symbolischen Tests sind gleichwertig zur Abbildungsprüfung zwischen den
beiden Erweiterungen, deren Bits aus `w` gelesen werden. -/
theorem isMap_values_iff_tests {rs : Code} {ys : List Sym} {a b w u v : ℕ}
    (hb : Bounded rs) (hx : ∀ y ∈ ys, y.base < 2 ^ rs.length)
    (hl : ys.length = rs.length)
    (ha : (w >>> u) % 2 ^ liftSize rs = a) (hd : (w >>> v) % 2 ^ liftSize rs = b) :
    isMap (liftCode rs b) (liftCode rs a)
        (fixLast rs (Tests.values rs.length w ys)) = true ↔
      Tests.holds w (schecks (smul rs u) rs v ys) := by
  have h := schecks_iff hb hb u v w ys hx hl
  -- Nur die unteren `liftSize rs` Bits bestimmen den erweiterten Code.
  rw [← liftCode_low rs (w >>> u), ← liftCode_low rs (w >>> v), ha, hd] at h
  exact h.symm

/-- Bestandene symbolische Tests liefern ein Paarmodell der Erweiterungen. -/
theorem pairModel_of_tests {H : Type} [Group H] {rs : Code} {xs : List H} {g : Images}
    {ys : List Sym} {a b w u v : ℕ}
    (hp : Presents rs xs) (hq : Presents rs (substW xs g)) (hb : Bounded rs)
    (hn : a ∈ normalBits rs) (hg : ys.map Sym.base = g)
    (hx : ∀ y ∈ ys, y.base < 2 ^ rs.length) (hl : ys.length = rs.length)
    (ha : (w >>> u) % 2 ^ liftSize rs = a) (hd : (w >>> v) % 2 ^ liftSize rs = b)
    (ht : Tests.holds w (schecks (smul rs u) rs v ys)) :
    PairModel rs xs (substW xs g) a b :=
  pairModel_of_images (img := Tests.values rs.length w ys) hp hq hb hn
    ((values_mod_base hx w).trans hg)
    ((isMap_values_iff_tests hb hx hl ha hd).mpr ht)

end Gruppen2048.PC.Mark
