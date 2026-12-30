module

public import Gruppen2048.CubicExtension

/-! Konstruktion der Schichtdaten aus einer kurzen exakten Folge.
Die quadratische Abbildung entsteht durch Verdoppeln von Urbildern. Sie ist
unabhängig von der Wahl der Urbilder, weil sich zwei Urbilder nur um ein
Element des Bildes von `i` unterscheiden und dieses Bild von zwei
annulliert wird. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

/-- Zu einer exakten Folge gibt es eine lineare Abbildung, die das Verdoppeln
in der mittleren Gruppe beschreibt. -/
theorem exists_square_of_exact {M : Type} [AddCommGroup M] {e h : ℕ}
    (i : Vec h →+ M) (p : M →+ Vec e)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : ∀ a, p a = 0 ↔ ∃ z, i z = a) :
    ∃ S : Vec e →ₗ[F] Vec h, ∀ a, i (S (p a)) = a + a := by
  -- Wahl eines Urbildes zu jedem Vektor.
  have hsec : ∃ s : Vec e → M, ∀ v, p (s v) = v :=
    ⟨fun v => (hp v).choose, fun v => (hp v).choose_spec⟩
  obtain ⟨s, hs⟩ := hsec
  -- Jedes Doppelte liegt im Bild von `i`.
  have hdouble : ∀ a : M, ∃ z, i z = a + a := by
    intro a
    apply (hex (a + a)).mp
    rw [map_add p, twice]
  have hsq : ∃ q : Vec e → Vec h, ∀ v, i (q v) = s v + s v :=
    ⟨fun v => (hdouble (s v)).choose, fun v => (hdouble (s v)).choose_spec⟩
  obtain ⟨q, hq⟩ := hsq
  -- Unabhängigkeit vom Urbild: Die Differenz zweier Urbilder kommt aus `i`.
  have key : ∀ a : M, i (q (p a)) = a + a := by
    intro a
    have hker : p (a - s (p a)) = 0 := by
      rw [map_sub p, hs, sub_self]
    obtain ⟨z, hz⟩ := (hex _).mp hker
    have hzz : i z + i z = 0 := by
      rw [← map_add i, twice, map_zero i]
    rw [hz, sub_add_sub_comm] at hzz
    exact (hq (p a)).trans (sub_eq_zero.mp hzz).symm
  have hzero : q 0 = 0 := by
    have h0 := key 0
    rw [map_zero p, add_zero] at h0
    apply hi
    rw [h0, map_zero i]
  have hadd : ∀ v w : Vec e, q (v + w) = q v + q w := by
    intro v w
    have hvw : p (s v + s w) = v + w := by
      rw [map_add p, hs, hs]
    have h1 := key (s v + s w)
    rw [hvw] at h1
    apply hi
    rw [h1, map_add i, hq, hq]
    exact add_add_add_comm _ _ _ _
  have hsmul : ∀ (c : F) (v : Vec e), q (c • v) = c • q v := by
    intro c v
    rcases scalar_cases c with hc | hc
    · rw [hc, zero_smul, zero_smul, hzero]
    · rw [hc, one_smul, one_smul]
  let S : Vec e →ₗ[F] Vec h :=
    { toFun := q
      map_add' := hadd
      map_smul' := fun c v => hsmul c v }
  exact ⟨S, fun a => key a⟩

/-- Jede kurze exakte Folge mit elementarabelschem Kern und Quotienten
liefert Schichtdaten mit den vorgegebenen Abbildungen. -/
theorem layers_of_exact {M : Type} [AddCommGroup M] {e h : ℕ}
    (i : Vec h →+ M) (p : M →+ Vec e)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : ∀ a, p a = 0 ↔ ∃ z, i z = a) :
    ∃ L : Layers M e h, L.inc = i ∧ L.proj = p := by
  obtain ⟨S, hS⟩ := exists_square_of_exact i p hi hp hex
  exact ⟨{ inc := i
           proj := p
           inj := hi
           surj := hp
           exact := hex
           square := S
           dbl := hS }, rfl, rfl⟩

/-- Die quadratische Abbildung ist durch Inklusion und Projektion
eindeutig bestimmt. -/
theorem Layers.square_unique {M : Type} [AddCommGroup M] {e h : ℕ}
    (L L' : Layers M e h) (hinc : L.inc = L'.inc) (hproj : L.proj = L'.proj) :
    L.square = L'.square := by
  apply LinearMap.ext
  intro v
  obtain ⟨a, rfl⟩ := L.surj v
  apply L.inj
  rw [L.dbl a, hinc, hproj, L'.dbl a]

end Gruppen2048.Binary.Third
