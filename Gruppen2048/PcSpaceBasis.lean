module

public import Gruppen2048.PcSpaceLabels
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Jeder Unterraum besitzt eine Maskenbasis

Ein Unterraum `U` vom Rang `k` ist das Bild einer linearen Abbildung
`f : Vec k → Vec d`. Die kodierten Bilder der Einheitsvektoren unter `f`
bilden eine Liste der Länge `k`. Ihre XOR-Kombinationen sind genau die
kodierten Vektoren von `U`. Der Beweis vergleicht Masken durch Entpacken in
jeder Dimension und verwendet, dass Entpacken nach Kodieren linear ist.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Der Eintrag an der Stelle `i` einer durch `List.ofFn` gegebenen Liste. -/
theorem ofFn_getElem_bang {k : ℕ} (g : Fin k → ℕ) (i : Fin k) :
    (List.ofFn g)[i.val]! = g i := by
  have hi : i.val < (List.ofFn g).length := by
    rw [List.length_ofFn]
    exact i.isLt
  rw [getElem!_pos (List.ofFn g) i.val hi]
  simp

/-- Kodieren und anschließendes Entpacken als lineare Abbildung. -/
noncomputable def unpackEncodeLinear {d : ℕ} {bs : List ℕ} (hl : bs.length = d) (m : ℕ) :
    Vec d →ₗ[F] Vec m where
  toFun v := unpack m (encode bs v)
  map_add' x y := by
    change unpack m (encode bs (x + y)) = unpack m (encode bs x) + unpack m (encode bs y)
    rw [encode_add hl, unpack_xor]
  map_smul' c x := by
    change unpack m (encode bs (c • x)) = c • unpack m (encode bs x)
    rw [unpack_encode hl (c • x), unpack_encode hl x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- Die Kodierung mit den Bildern der Einheitsvektoren ist die Verkettung
der linearen Abbildung `f` mit der ursprünglichen Kodierung. -/
theorem encode_ofFn_linear {d k : ℕ} {bs : List ℕ} (hl : bs.length = d)
    (f : Vec k →ₗ[F] Vec d) (x : Vec k) :
    encode (List.ofFn fun i : Fin k => encode bs (f (unit i))) x = encode bs (f x) := by
  have hy : (List.ofFn fun i : Fin k => encode bs (f (unit i))).length = k := by
    simp
  apply eq_of_unpack
  intro m
  calc
    unpack m (encode (List.ofFn fun i : Fin k => encode bs (f (unit i))) x)
        = ∑ i : Fin k, x i •
            unpack m ((List.ofFn fun j : Fin k => encode bs (f (unit j)))[i.val]!) :=
          unpack_encode hy x
    _ = ∑ i : Fin k, x i • unpackEncodeLinear hl m (f (unit i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact congrArg (fun a : ℕ => x i • unpack m a)
            (ofFn_getElem_bang (fun j : Fin k => encode bs (f (unit j))) i)
    _ = unpackEncodeLinear hl m (f (∑ i : Fin k, x i • (unit i : Vec k))) := by
          simp only [map_sum, map_smul]
    _ = unpack m (encode bs (f x)) :=
          congrArg (fun v : Vec k => unpack m (encode bs (f v))) (vec_units x)

/-- Ein Unterraum vom Rang `k` ist das Bild einer linearen Abbildung auf `Vec k`. -/
theorem exists_linear_param {d k : ℕ} {U : Space.Plane d} (hu : Space.rankOf U = k) :
    ∃ f : Vec k →ₗ[F] Vec d, ∀ y : Vec d, y ∈ U ↔ ∃ x : Vec k, f x = y := by
  have hk : Module.finrank F (Vec k) = k := by
    first
      | exact Module.finrank_fin_fun F
      | simp
  have hr : Module.finrank F (Vec k) = Module.finrank F U := hk.trans hu.symm
  -- Gleicher Rang liefert eine lineare Äquivalenz.
  obtain ⟨e⟩ : Nonempty (Vec k ≃ₗ[F] U) := by
    first
      | exact ⟨LinearEquiv.ofFinrankEq _ _ hr⟩
      | exact ⟨LinearEquiv.ofFinrankEq hr⟩
  refine ⟨(Submodule.subtype U).comp e.toLinearMap, fun y => ?_⟩
  constructor
  · intro hy
    exact ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
  · rintro ⟨x, rfl⟩
    exact (e x).2

/-- Jeder Unterraum vom Rang `k` wird durch eine Liste von `k` Masken realisiert. -/
theorem basis_of_space {d k : ℕ} {bs : List ℕ} {U : Space.Plane d}
    (hl : bs.length = d) (hu : Space.rankOf U = k) :
    ∃ ys : List ℕ, ys.length = k ∧ RealizesSpace bs ys U := by
  obtain ⟨f, hf⟩ := exists_linear_param hu
  have hy : (List.ofFn fun i : Fin k => encode bs (f (unit i))).length = k := by
    simp
  refine ⟨List.ofFn fun i : Fin k => encode bs (f (unit i)), hy, ?_⟩
  intro a
  constructor
  · intro ha
    obtain ⟨x, hx⟩ := (mem_combos_iff_encode hy a).mp ha
    exact ⟨f x, (hf (f x)).mpr ⟨x, rfl⟩, (encode_ofFn_linear hl f x).symm.trans hx⟩
  · rintro ⟨v, hv, hva⟩
    obtain ⟨x, hx⟩ := (hf v).mp hv
    apply (mem_combos_iff_encode hy a).mpr
    exact ⟨x, (encode_ofFn_linear hl f x).trans ((congrArg (encode bs) hx).trans hva)⟩

end Gruppen2048.PC.Plane
