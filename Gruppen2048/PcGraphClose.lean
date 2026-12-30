module

public import Gruppen2048.PcGraphWalk
public import Gruppen2048.PcGraphSet
public import Gruppen2048.PcFrameRoute

/-!
# Abschluss von Graphenfamilien unter Zügen

Ein gekreuzter Zug ohne Basiswechsel erhält die durch Graphen beschriebenen
Gruppen. Zusammen mit der Verträglichkeit mit einer Familie linearer Abbildungen
überträgt sich diese Eigenschaft entlang eines geprüften Erreichbarkeitsweges
von den Erzeugern auf die gesamte Familie. Außerdem wird die Surjektivität einer
Bitmatrix aus einer Rechtsinversen auf den Einheitsvektoren gewonnen.
-/

@[expose] public section

namespace Gruppen2048.PC.Graph

open Gruppen2048.Binary Plane

/-- Ein gekreuzter Zug, der die Basis der Masken festhält, erhält die durch
Graphen beschriebenen Gruppen. -/
theorem cross_keeps {rs : Code} {bs g p : List ℕ} {T : Vec 16 →ₗ[F] Vec 16}
    (hs : Cross rs bs bs g T) (hl : bs.length = 8) : KeepsGraph p rs bs T := by
  intro G _ q r he hb
  obtain ⟨H, hH, hshape, φ, xs, hsurj, hker, hp, hlines⟩ := hb
  have hp' : Presents rs xs := hp
  have hlines' : ∀ a ∈ (combos (rowBits bs q.val)).tail,
      HasLine φ rs xs a := hlines
  -- Die Masken des Bildgraphen gehören zum substituierten Erzeugersystem.
  have hn : ∀ a ∈ (combos (rowBits bs r.val)).tail,
      HasLine φ rs (Mark.substW xs g) a := hs.lines hl hl hp' he hlines'
  have hpres : Presents rs (Mark.substW xs g) := hs.presents hp'
  exact ⟨H, hH, hshape, φ, Mark.substW xs g, hsurj, hker, hpres, hn⟩

/-- Permutieren `U` und `V` die Familie `A` durch Verkettung von rechts, so gilt
dies auch für `U.comp V`. -/
theorem permuted_comp {n : ℕ} {A : Fin n → Vec 16 →ₗ[F] Vec 16} {U V : Vec 16 →ₗ[F] Vec 16}
    (hu : Permuted A 15 U) (hv : Permuted A 15 V) : Permuted A 15 (U.comp V) := by
  obtain ⟨hu1, σ, hσ⟩ := hu
  obtain ⟨hv1, τ, hτ⟩ := hv
  refine ⟨fun x => ?_, σ.trans τ, fun j => ?_⟩
  · exact (hu1 (V x)).trans (hv1 x)
  · -- Erst wirkt `σ` durch `U`, danach `τ` durch `V`.
    have h1 : (A j).comp (U.comp V) = ((A j).comp U).comp V :=
      LinearMap.ext fun _ => rfl
    have h2 : ((A j).comp U).comp V = (A (σ j)).comp V := by
      rw [hσ j]
    exact h1.trans (h2.trans (hτ (σ j)))

/-- Erhalten alle Erzeuger die beschriebenen Gruppen und permutieren sie die
Familie der Bitmatrizen, so gilt beides für jedes Mitglied der Familie, das auf
dem geprüften Weg erreicht wird. -/
theorem close_table {n : ℕ} {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)} {p bs : List ℕ} {rs : Code}
    (hl : ms.length = n) (hv : ms.all (matrixValid 16) = true)
    (hg : ∀ g ∈ gens, g.length = 16) (he : bitMap 16 ms[0]! = LinearMap.id)
    (hc : routeCheck n ms gens route = true)
    (hG : ∀ g ∈ gens, KeepsGraph p rs bs (bitMap 16 g) ∧ Permuted (Plane.family 16 n ms) 15 (bitMap 16 g))
    (i : Fin n) : KeepsGraph p rs bs (Plane.family 16 n ms i) ∧ Permuted (Plane.family 16 n ms) 15 (Plane.family 16 n ms i) := by
  -- Die Identität permutiert die Familie trivial.
  have hid : Permuted (Plane.family 16 n ms) 15
      (LinearMap.id : Vec 16 →ₗ[F] Vec 16) :=
    ⟨fun _ => rfl, Equiv.refl _, fun j => LinearMap.comp_id _⟩
  have hstart : KeepsGraph p rs bs (LinearMap.id : Vec 16 →ₗ[F] Vec 16) ∧
      Permuted (Plane.family 16 n ms) 15 (LinearMap.id : Vec 16 →ₗ[F] Vec 16) :=
    ⟨KeepsGraph.id p rs bs, hid⟩
  -- Beide Eigenschaften zusammen sind unter Verkettung abgeschlossen.
  have hmul : ∀ U V : Vec 16 →ₗ[F] Vec 16,
      (KeepsGraph p rs bs U ∧ Permuted (Plane.family 16 n ms) 15 U) →
      (KeepsGraph p rs bs V ∧ Permuted (Plane.family 16 n ms) 15 V) →
      (KeepsGraph p rs bs (U.comp V) ∧
        Permuted (Plane.family 16 n ms) 15 (U.comp V)) := by
    intro U V hU hV
    obtain ⟨hU1, hU2⟩ := hU
    obtain ⟨hV1, hV2⟩ := hV
    have hfix : ∀ x, V x 15 = x 15 := hV2.1
    exact ⟨KeepsGraph.comp hU1 hV1 hfix, permuted_comp hU2 hV2⟩
  exact route_induct_comp hl hv hg he hc
    (fun U => KeepsGraph p rs bs U ∧ Permuted (Plane.family 16 n ms) 15 U)
    hstart hmul hG i

/-- Bildet `b` die Spalten von `c` auf die Zweierpotenzen ab, so ist die
Bitmatrix `c` eine Rechtsinverse von `b`, und `b` ist surjektiv. -/
theorem surj_of_cols {b c : List ℕ} (hl : b.length = 5)
    (hc : ∀ j : Fin 5, applyBits b (c[j.val]!) = 2^j.val) : Function.Surjective (bitMap 5 b) := by
  have hcomp : (bitMap 5 b).comp (bitMap 5 c) = LinearMap.id := by
    apply linearMap_ext_unit
    intro j
    -- Der Einheitsvektor wird auf die zugehörige Spalte abgebildet.
    have h1 : bitMap 5 c (unit j) = unpack 5 (c[j.val]!) := by
      first
        | exact bitMap_unit ..
        | rw [bitMap_unit]
        | simp [bitMap_unit]
    have h2 : bitMap 5 b (unpack 5 (c[j.val]!)) =
        unpack 5 (applyBits b (c[j.val]!)) := bitMap_unpack hl _
    -- Die Zweierpotenz ist die gepackte Form des Einheitsvektors.
    have h3 : unpack 5 (2 ^ j.val) = unit j := by
      first
        | exact unpack_pow ..
        | exact (unpack_pow ..).symm
        | exact unpack_pow j.isLt
        | rw [unpack_pow]
        | simp [unpack_pow]
    calc ((bitMap 5 b).comp (bitMap 5 c)) (unit j)
        = bitMap 5 b (bitMap 5 c (unit j)) := rfl
      _ = bitMap 5 b (unpack 5 (c[j.val]!)) := by rw [h1]
      _ = unpack 5 (applyBits b (c[j.val]!)) := h2
      _ = unpack 5 (2 ^ j.val) := by rw [hc j]
      _ = unit j := h3
      _ = (LinearMap.id : Vec 5 →ₗ[F] Vec 5) (unit j) := rfl
  intro x
  have hx : bitMap 5 b (bitMap 5 c x) = x := LinearMap.congr_fun hcomp x
  exact ⟨bitMap 5 c x, hx⟩

end Gruppen2048.PC.Graph
