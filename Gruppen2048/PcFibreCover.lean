module

public import Gruppen2048.PcLayerBasis
public import Gruppen2048.PcFibreIso
public import Gruppen2048.PcLayerTest
public import Gruppen2048.PcReduce

/-!
# Normierte Präsentationen der eindimensionalen Quotienten

Von der letzten Schicht wählen wir k Koordinaten, die deren Elemente
trennen. Jeder zugehörige Quotient besitzt eine normierte Präsentation
über derselben vorgegebenen Erzeugerliste der Elterngruppe. Bei der
Normierung ändern sich nur die Urbilder, nicht die projizierten Erzeuger.
Das Faserprodukt dieser Quotienten rekonstruiert die ursprüngliche Gruppe.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {G H : Type} [Group G] [Group H] {rs : Code} {xs : List H}
  {p : List ℕ} {k : ℕ} {t : Code → ℕ → Bool}

/-- Die Änderung der Hebungen um ein Kernelement bewahrt die Projektion. -/
theorem map_modify (π : G →* H) {z : G} (hz : π z = 1) (ys : List G) (c : ℕ) :
    (PC.modify ys z c).map π = ys.map π := by
  induction ys generalizing c with
  | nil => rfl
  | cons y ys ih =>
    simp only [PC.modify, List.map_cons, map_mul, map_pow, hz, one_pow, one_mul, ih]

/-- Eine Projektion mit Kern der Ordnung zwei lässt sich über den
vorgegebenen Erzeugern der Bildgruppe normiert präsentieren. -/
theorem Presents.normal_projection (hp : Presents rs xs) (hb : Bounded rs)
    (π : G →* H) (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2) :
    ∃ b ∈ normalBits rs, ∃ (ys : List G) (z : G),
      Presents (liftCode rs b) (ys ++ [z]) ∧ ys.map π = xs ∧ π z = 1 := by
  obtain ⟨z,hz,hc,hker⟩ := kernel_pair hk
  have hpair (x : G) : π x = 1 ↔ x = 1 ∨ x = z := by
    simpa only [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] using hker x
  have hz' : π z = 1 := (hpair z).mpr (Or.inr rfl)
  obtain ⟨ys,b,hmap,hq⟩ := hp.exists_extension_bits hb π hπ z hz hc hpair
  obtain ⟨u,_,hu,hp'⟩ := hq.normalize hb hc (Extension.square π z hpair hz)
  have hl : b.val < 2 ^ liftSize rs := by rw [liftSize_eq hb]; exact b.isLt
  have hn : b.val ^^^ delta rs u ∈ normalBits rs :=
    (mem_solutions hb _ _).mpr ⟨Nat.xor_lt_two_pow hl (delta_lt rs u), ⟨G, _, _, hp'⟩, hu⟩
  exact ⟨_,hn,_,z,hp',(map_modify π hz' ys u).trans hmap,hz'⟩

/-- Ist die letzte Schicht wirklich hinzugekommen, besteht der normierte
Code den Wachstumstest für das Elternprofil. -/
theorem Presents.normal_projection_test (hp : Presents rs xs) (hr : Ready p t rs)
    (hg : HasShape G (p ++ [1])) (π : G →* H) (hπ : Function.Surjective π)
    (hk : Nat.card π.ker = 2) :
    ∃ b ∈ normalBits rs, t rs b = true ∧ ∃ (ys : List G) (z : G),
      Presents (liftCode rs b) (ys ++ [z]) ∧ ys.map π = xs ∧ π z = 1 := by
  obtain ⟨b,hn,ys,z,hq,hm,hz⟩ := hp.normal_projection hr.1 π hπ hk
  exact ⟨b,hn,(hr.2 hq).1.mp hg,ys,z,hq,hm,hz⟩

variable [Finite G] [Finite H]

/-- Jede letzte Schicht ist das Faserprodukt von k eindimensionalen
Erweiterungen mit demselben Elternquotienten. -/
theorem HasShape.fibre_family (hg : HasShape G (p ++ [k])) (hh : HasShape H p)
    (φ : G →* H) (hφ : Function.Surjective φ) (hk : Nat.card φ.ker = 2 ^ k) :
    ∃ (N : Fin k → Subgroup G) (_ : ∀ i, (N i).Normal) (hNK : ∀ i, N i ≤ φ.ker),
      let π := Fibre.familyProj φ N hNK
      (∃ e : G ≃* Fibre.bundle π, ∀ x, Fibre.base π (e x) = φ x) ∧
        ∀ i, HasShape (G ⧸ N i) (p ++ [1]) ∧ Function.Surjective (π i) ∧
          Nat.card (π i).ker = 2 := by
  have he := hg.layer_ker_eq hh φ hφ hk
  obtain ⟨hsq,hc⟩ := (series_succ_eq_bot_iff p.length).mp hg.last_layer.2
  have hz : ∀ x ∈ φ.ker, x ^ 2 = 1 ∧ x ∈ Subgroup.center G :=
    fun x hx => ⟨hsq x (he.le hx), hc (he.le hx)⟩
  obtain ⟨N,hn,hNK,hN,hsep⟩ := layer_basis hk hz
  refine ⟨N,hn,hNK,Fibre.family_iso φ hφ hk N hNK hN hsep,?_⟩
  intro i
  exact ⟨(hh.layer_test φ hφ hk hz).mp hg (N i) (hn i) (hNK i) (hN i),
    Fibre.familyProj_surjective hφ hNK i, Fibre.familyProj_ker_card hφ hNK hN i⟩

/-- Die Faktoren des Faserprodukts haben normierte, vom Profiltest
akzeptierte Präsentationen mit gemeinsamer Projektion der Erzeuger. -/
theorem HasShape.fibre_cover (hg : HasShape G (p ++ [k])) (hh : HasShape H p)
    (φ : G →* H) (hφ : Function.Surjective φ) (hk : Nat.card φ.ker = 2 ^ k)
    (hp : Presents rs xs) (hr : Ready p t rs) :
    ∃ (N : Fin k → Subgroup G) (_ : ∀ i, (N i).Normal) (hNK : ∀ i, N i ≤ φ.ker),
      let π := Fibre.familyProj φ N hNK
      (∃ e : G ≃* Fibre.bundle π, ∀ x, Fibre.base π (e x) = φ x) ∧
        ∀ i, ∃ b ∈ normalBits rs, t rs b = true ∧
          ∃ (ys : List (G ⧸ N i)) (z : G ⧸ N i),
            Presents (liftCode rs b) (ys ++ [z]) ∧ ys.map (π i) = xs ∧ π i z = 1 := by
  obtain ⟨N,hn,hNK,he,hi⟩ := hg.fibre_family hh φ hφ hk
  refine ⟨N,hn,hNK,he,?_⟩
  intro i
  obtain ⟨hshape,hπ,hcard⟩ := hi i
  exact hp.normal_projection_test hr hshape _ hπ hcard

end Gruppen2048.PC
