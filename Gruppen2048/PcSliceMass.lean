module

public import Gruppen2048.PcSliceRank
public import Gruppen2048.PcSliceSame
public import Gruppen2048.PcChildSet
public import Gruppen2048.PcFibreMass

/-!
# Massenformel für Schnitte

Die zulässigen Masken eines Codes `rs` seien genau die Vektoren mit nicht
verschwindender Koordinate `i`. Eine Familie linearer Abbildungen, welche diese
Koordinate und die beschriebenen Gruppen erhält, wirkt auf dem Schnitt. Wird die
Familie von den Zügen nur permutiert, so liefert die Massenformel für Fasern
die Anzahl der Kinder von `rs`.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-! ### Die Wirkung auf dem Schnitt -/

/-- Das Bild eines Vektors aus dem Schnitt, wieder als Element des Schnitts aufgefasst. -/
def sliceAct {d : ℕ} {I : Type} {i : Fin d} (A : I → Vec d →ₗ[F] Vec d)
    (hrow : ∀ j (x : Vec d), A j x i = x i) (j : I) (x : Slice i) : Slice i :=
  ⟨A j x.val, fun h => x.property ((hrow j x.val).symm.trans h)⟩

/-- Der zugrunde liegende Vektor von `sliceAct`. -/
theorem sliceAct_val {d : ℕ} {I : Type} {i : Fin d} (A : I → Vec d →ₗ[F] Vec d)
    (hrow : ∀ j (x : Vec d), A j x i = x i) (j : I) (x : Slice i) :
    (sliceAct A hrow j x).val = A j x.val :=
  rfl

/-- Ein Element des Schnitts ist genau dann fest, wenn sein Vektor fest ist. -/
theorem sliceAct_eq_self_iff {d : ℕ} {I : Type} {i : Fin d} (A : I → Vec d →ₗ[F] Vec d)
    (hrow : ∀ j (x : Vec d), A j x i = x i) (j : I) (x : Slice i) :
    sliceAct A hrow j x = x ↔ A j x.val = x.val :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Die Anzahl der Fixpunkte von `sliceAct` ist die Anzahl der Fixvektoren im Schnitt. -/
theorem card_fixed_sliceAct {d : ℕ} {I : Type} {i : Fin d} (A : I → Vec d →ₗ[F] Vec d)
    (hrow : ∀ j (x : Vec d), A j x i = x i) (j : I) :
    Nat.card {x : Slice i // sliceAct A hrow j x = x} =
      Nat.card {x : Slice i // A j x.val = x.val} :=
  Nat.card_congr
    (Equiv.subtypeEquivRight (fun x => sliceAct_eq_self_iff A hrow j x))

/-- Erhält die Familie die beschriebenen Gruppen, so gilt dies auch für `sliceAct`. -/
theorem sliceAct_code {d : ℕ} {I : Type} {i : Fin d} {rs : Code} {bs : List ℕ}
    (A : I → Vec d →ₗ[F] Vec d) (hrow : ∀ j (x : Vec d), A j x i = x i)
    (hk : ∀ j, FixesCodes rs bs (A j)) (j : I) (x : Slice i)
    {G : Type} [Group G] :
    HasCode G (liftCode rs (encode bs (sliceAct A hrow j x).val)) ↔
      HasCode G (liftCode rs (encode bs x.val)) :=
  hk j x.val

/-- Der Schnitt ist endlich. -/
theorem finite_slice {d : ℕ} (i : Fin d) : Finite (Slice i) :=
  inferInstance

/-- Beschreiben zwei Elemente des Schnitts dieselbe Gruppe, so haben sie bis auf eine
Permutation der Indizes dieselben Bilder. -/
theorem SliceSteps.exists_perm_sliceAct {d : ℕ} {I : Type} {bs p : List ℕ}
    {gs : Mark.Moves} {rs : Code} {t : Code → ℕ → Bool} {i : Fin d}
    {A : I → Vec d →ₗ[F] Vec d}
    (hs : SliceSteps rs bs gs A (fun x => x i ≠ 0))
    (hrow : ∀ j (x : Vec d), A j x i = x i)
    (hpos : 0 < p.length) (hr : Ready p t rs) (hm : Mark.Marked p rs gs)
    (hinj : Function.Injective (encode (d := d) bs))
    (hv : ∀ x : Vec d, x i ≠ 0 → encode bs x ∈ viable rs t)
    {G : Type} [Group G] [Finite G] (x y : Slice i)
    (hg : HasShape G (p ++ [1]))
    (ha : HasCode G (liftCode rs (encode bs x.val)))
    (hb : HasCode G (liftCode rs (encode bs y.val))) :
    ∃ σ : Equiv.Perm I, ∀ j, sliceAct A hrow j x = sliceAct A hrow (σ j) y := by
  obtain ⟨σ, hσ⟩ := hs.same (x := x.val) (y := y.val) hm hr hpos hinj hv
    x.property y.property hg ha hb
  exact ⟨σ, fun j => Subtype.ext (hσ j)⟩

/-! ### Der Hauptsatz -/

/-- Massenformel für Schnitte: Die Gesamtzahl der Fixvektoren im Schnitt ist das Produkt
aus der Anzahl der Kinder von `rs` und der Anzahl der Indizes. -/
theorem slice_mass {d : ℕ} {I : Type} [Fintype I] {bs p : List ℕ} {gs : Mark.Moves}
    {rs : Code} {t : Code → ℕ → Bool} (i : Fin d)
    (hp : ∀ a ∈ p ++ [1], 0 < a) (ht : (p ++ [1]).sum = 11) (hpos : 0 < p.length)
    (hr : Ready p t rs) (hm : Mark.Marked p rs gs)
    (hinj : Function.Injective (encode (d := d) bs))
    (hv : ∀ x : Vec d, x i ≠ 0 → encode bs x ∈ viable rs t)
    (hc : ∀ a ∈ viable rs t, ∃ x : Vec d, x i ≠ 0 ∧ encode bs x = a)
    (A : I → Vec d →ₗ[F] Vec d)
    (hrow : ∀ j (x : Vec d), A j x i = x i)
    (hk : ∀ j, FixesCodes rs bs (A j))
    (hs : SliceSteps rs bs gs A (fun x => x i ≠ 0)) :
    ∑ j : I, Nat.card {x : Slice i // A j x.val = x.val} =
      Nat.card ↥(childSet p rs) * Fintype.card I := by
  -- Der Schnitt durchläuft genau die zulässigen Masken.
  have hcover : ∀ a ∈ viable rs t, ∃ x : Slice i, encode bs x.val = a := by
    intro a ha
    obtain ⟨x, hx, he⟩ := hc a ha
    exact ⟨⟨x, hx⟩, he⟩
  -- Der Schnitt bildet surjektiv auf die Kindermenge ab.
  obtain ⟨f, hsurj, hf⟩ := child_surjection hp ht hr hm.sound
    (fun x : Slice i => encode bs x.val) (fun x => hv x.val x.property) hcover
  -- Quelle und Ziel dieser Abbildung sind endlich.
  have hfinX : Finite (Slice i) := finite_slice i
  have hfinY : Finite ↥(childSet p rs) := Finite.of_surjective f hsurj
  -- Die Wirkung erhält die Fasern.
  have hinv : ∀ (j : I) (x : Slice i), f (sliceAct A hrow j x) = f x := by
    intro j x
    obtain ⟨G, hG, hfin, hshape, hx, _⟩ := (hf x x).mp rfl
    exact (hf (sliceAct A hrow j x) x).mpr
      ⟨G, hG, hfin, hshape, (sliceAct_code A hrow hk j x).mpr hx, hx⟩
  -- Elemente derselben Faser haben bis auf eine Permutation dieselben Bilder.
  have hperm : ∀ x y : Slice i, f x = f y →
      ∃ σ : Equiv.Perm I, ∀ j, sliceAct A hrow j x = sliceAct A hrow (σ j) y := by
    intro x y h
    obtain ⟨G, hG, hfin, hshape, hx, hy⟩ := (hf x y).mp h
    exact hs.exists_perm_sliceAct hrow hpos hr hm hinj hv x y hshape hx hy
  -- Anwendung der Massenformel für Fasern.
  have hmass := mass_of_fibres f hsurj (sliceAct A hrow) hinv hperm
  calc
    ∑ j : I, Nat.card {x : Slice i // A j x.val = x.val} =
        ∑ j : I, Nat.card {x : Slice i // sliceAct A hrow j x = x} :=
      Finset.sum_congr rfl (fun j _ => (card_fixed_sliceAct A hrow j).symm)
    _ = Nat.card ↥(childSet p rs) * Nat.card I := hmass
    _ = Nat.card ↥(childSet p rs) * Fintype.card I := by
      rw [Nat.card_eq_fintype_card (α := I)]

/-! ### Folgerungen -/

/-- Fassung mit vorgegebenen Fixpunktzahlen: Die Zahlen `c j` dürfen auf beliebige Weise
berechnet sein, etwa durch Ränge von Bitmatrizen. -/
theorem slice_mass_of_counts {d : ℕ} {I : Type} [Fintype I] {bs p : List ℕ}
    {gs : Mark.Moves} {rs : Code} {t : Code → ℕ → Bool} (i : Fin d)
    (hp : ∀ a ∈ p ++ [1], 0 < a) (ht : (p ++ [1]).sum = 11) (hpos : 0 < p.length)
    (hr : Ready p t rs) (hm : Mark.Marked p rs gs)
    (hinj : Function.Injective (encode (d := d) bs))
    (hv : ∀ x : Vec d, x i ≠ 0 → encode bs x ∈ viable rs t)
    (hc : ∀ a ∈ viable rs t, ∃ x : Vec d, x i ≠ 0 ∧ encode bs x = a)
    (A : I → Vec d →ₗ[F] Vec d)
    (hrow : ∀ j (x : Vec d), A j x i = x i)
    (hk : ∀ j, FixesCodes rs bs (A j))
    (hs : SliceSteps rs bs gs A (fun x => x i ≠ 0))
    (c : I → ℕ)
    (hcount : ∀ j, Nat.card {x : Slice i // A j x.val = x.val} = c j) :
    ∑ j : I, c j = Nat.card ↥(childSet p rs) * Fintype.card I :=
  (Finset.sum_congr rfl (fun j _ => (hcount j).symm)).trans
    (slice_mass i hp ht hpos hr hm hinj hv hc A hrow hk hs)

/-- Aufgelöste Fassung: Die Anzahl der Kinder ist die mittlere Fixpunktzahl. -/
theorem card_childSet_eq_div {d : ℕ} {I : Type} [Fintype I] [Nonempty I]
    {bs p : List ℕ} {gs : Mark.Moves} {rs : Code} {t : Code → ℕ → Bool} (i : Fin d)
    (hp : ∀ a ∈ p ++ [1], 0 < a) (ht : (p ++ [1]).sum = 11) (hpos : 0 < p.length)
    (hr : Ready p t rs) (hm : Mark.Marked p rs gs)
    (hinj : Function.Injective (encode (d := d) bs))
    (hv : ∀ x : Vec d, x i ≠ 0 → encode bs x ∈ viable rs t)
    (hc : ∀ a ∈ viable rs t, ∃ x : Vec d, x i ≠ 0 ∧ encode bs x = a)
    (A : I → Vec d →ₗ[F] Vec d)
    (hrow : ∀ j (x : Vec d), A j x i = x i)
    (hk : ∀ j, FixesCodes rs bs (A j))
    (hs : SliceSteps rs bs gs A (fun x => x i ≠ 0)) :
    Nat.card ↥(childSet p rs) =
      (∑ j : I, Nat.card {x : Slice i // A j x.val = x.val}) / Fintype.card I := by
  have hcard : 0 < Fintype.card I := Fintype.card_pos
  rw [slice_mass i hp ht hpos hr hm hinj hv hc A hrow hk hs]
  exact (Nat.mul_div_cancel (Nat.card ↥(childSet p rs)) hcard).symm

end Gruppen2048.PC.Plane
