module

public import Gruppen2048.PcHom
public import Gruppen2048.PcDouble
public import Mathlib.Algebra.Group.PUnit

/-! Aufbau binärer polyzyklischer Präsentationen.

Ist `H` durch `rs` präsentiert und erfüllt ein Automorphismus `τ` die
Verträglichkeitsbedingungen einer weiteren Zeile `r`, so wird die Erweiterung
`PcDouble.Model` durch `r :: rs` präsentiert. Den Anfang bildet die triviale
Gruppe mit der leeren Präsentation. -/

@[expose] public section

namespace Gruppen2048.PC

/-! ### Normalwörter im Modell -/

/-- Ein Bitwort im Modell: Die höheren Bits bestimmen den Anteil in `H`,
das unterste Bit gibt an, ob der neue Erzeuger vorkommt. -/
theorem word_gen_cons {H : Type} [Group H] {τ : H ≃* H} {c : H}
    (hτ : ∀ a, τ (τ a) * c = c * a) (hc : τ c = c) (xs : List H) (n : ℕ) :
    word (PcDouble.gen hτ hc :: xs.map (PcDouble.incl hτ hc)) n =
      (⟨word xs (n >>> 1), n.testBit 0⟩ : PcDouble.Model τ c hτ hc) := by
  have hw := word_map (PcDouble.incl hτ hc) xs (n >>> 1)
  rw [word, hw]
  by_cases h : n.testBit 0 = true
  · have e := PcDouble.incl_mul_gen hτ hc (word xs (n >>> 1))
    rw [← h] at e
    exact Eq.trans (ite_eq_left h) e
  · have h' : n.testBit 0 = false := by
      simpa only [Bool.not_eq_true] using h
    have e := PcDouble.incl_apply hτ hc (word xs (n >>> 1))
    rw [← h'] at e
    exact Eq.trans (ite_eq_right h) e

/-- Nummerierung des Modells: Das unterste Bit wird abgespalten, der Rest
nummeriert `H` durch Normalwörter. -/
noncomputable def Presents.consEquiv {H : Type} [Group H] {rs : Code} {xs : List H}
    (hp : Presents rs xs) {τ : H ≃* H} {c : H}
    (hτ : ∀ a, τ (τ a) * c = c * a) (hc : τ c = c) :
    Fin (2 ^ (rs.length + 1)) ≃ PcDouble.Model τ c hτ hc :=
  (splitFin rs.length).trans
    ((Equiv.prodCongr hp.indexEquiv (Equiv.refl Bool)).trans
      (PcDouble.equivProd hτ hc).symm)

theorem Presents.consEquiv_apply {H : Type} [Group H] {rs : Code} {xs : List H}
    (hp : Presents rs xs) {τ : H ≃* H} {c : H}
    (hτ : ∀ a, τ (τ a) * c = c * a) (hc : τ c = c)
    (n : Fin (2 ^ (rs.length + 1))) :
    hp.consEquiv hτ hc n =
      (⟨word xs (n.val >>> 1), n.val.testBit 0⟩ : PcDouble.Model τ c hτ hc) := rfl

/-! ### Der Konstruktionsschritt -/

/-- Die Relationen der verlängerten Präsentation gelten im Modell. -/
theorem Relations.cons {H : Type} [Group H] {rs : Code} {xs : List H}
    (hr : Relations rs xs) (r : Row) (τ : H ≃* H)
    (hτ : ∀ a, τ (τ a) * word xs r.sq = word xs r.sq * a)
    (hc : τ (word xs r.sq) = word xs r.sq)
    (him : xs.map τ = r.images.map (word xs)) :
    Relations (r :: rs) (PcDouble.gen hτ hc :: xs.map (PcDouble.incl hτ hc)) := by
  -- Quadratregel des neuen Erzeugers
  have h2 : PcDouble.gen hτ hc ^ 2 = word (xs.map (PcDouble.incl hτ hc)) r.sq :=
    Eq.trans (PcDouble.gen_sq hτ hc) (word_map (PcDouble.incl hτ hc) xs r.sq).symm
  -- Konjugation der alten Erzeuger mit dem neuen
  have h3 : (xs.map (PcDouble.incl hτ hc)).map
        (fun y => PcDouble.gen hτ hc * y * (PcDouble.gen hτ hc)⁻¹) =
      r.images.map (word (xs.map (PcDouble.incl hτ hc))) := by
    calc (xs.map (PcDouble.incl hτ hc)).map
          (fun y => PcDouble.gen hτ hc * y * (PcDouble.gen hτ hc)⁻¹)
        = (xs.map τ).map (PcDouble.incl hτ hc) := by
          rw [List.map_map, List.map_map]
          apply List.map_congr_left
          intro a _
          exact PcDouble.gen_conj hτ hc a
      _ = (r.images.map (word xs)).map (PcDouble.incl hτ hc) := by rw [him]
      _ = r.images.map (word (xs.map (PcDouble.incl hτ hc))) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro n _
          exact (word_map (PcDouble.incl hτ hc) xs n).symm
  exact ⟨Relations.map_hom (PcDouble.incl hτ hc) hr, h2, h3⟩

/-- Konstruktionssatz: Eine Präsentation von `H` und ein verträglicher
Automorphismus liefern eine Präsentation der Erweiterung vom Index zwei. -/
theorem Presents.cons {H : Type} [Group H] {rs : Code} {xs : List H}
    (hp : Presents rs xs) (r : Row) (τ : H ≃* H)
    (hτ : ∀ a, τ (τ a) * word xs r.sq = word xs r.sq * a)
    (hc : τ (word xs r.sq) = word xs r.sq)
    (him : xs.map τ = r.images.map (word xs)) :
    Presents (r :: rs) (PcDouble.gen hτ hc :: xs.map (PcDouble.incl hτ hc)) where
  rels := Relations.cons hp.rels r τ hτ hc him
  bij := by
    have he : (fun n : Fin (2 ^ (rs.length + 1)) =>
        word (PcDouble.gen hτ hc :: xs.map (PcDouble.incl hτ hc)) n.val) =
        ⇑(hp.consEquiv hτ hc) :=
      funext fun n =>
        Eq.trans (word_gen_cons hτ hc xs n.val) (hp.consEquiv_apply hτ hc n).symm
    have hb := (hp.consEquiv hτ hc).bijective
    rw [← he] at hb
    exact hb

/-! ### Die leere Präsentation -/

/-- Jede triviale Gruppe wird durch die leere Folge präsentiert. -/
theorem presents_nil_of_subsingleton {G : Type} [Group G] [Subsingleton G] :
    Presents ([] : Code) ([] : List G) where
  rels := trivial
  bij := by
    have h1 : 2 ^ ([] : Code).length = 1 := by simp
    refine ⟨fun a b _ => Fin.ext ?_,
      fun g => ⟨⟨0, Nat.two_pow_pos _⟩, Subsingleton.elim _ _⟩⟩
    have ha : a.val < 1 := lt_of_lt_of_eq a.isLt h1
    have hb : b.val < 1 := lt_of_lt_of_eq b.isLt h1
    exact Eq.trans (Nat.lt_one_iff.mp ha) (Nat.lt_one_iff.mp hb).symm

/-- Die einelementige Gruppe `Unit` mit der leeren Erzeugerliste. -/
theorem presents_nil : Presents ([] : Code) ([] : List Unit) :=
  presents_nil_of_subsingleton

/-- Die leere Präsentation wird durch eine Gruppe realisiert. -/
theorem realizes_nil : ∃ (H : Type) (_ : Group H) (xs : List H), Presents [] xs :=
  ⟨Unit, inferInstance, [], presents_nil⟩

end Gruppen2048.PC
