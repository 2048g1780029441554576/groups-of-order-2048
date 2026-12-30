module

public import Gruppen2048.PcMarkWords

/-!
# Kerntest für Bilderlisten

Eine geprüfte Bilderliste `a` beschreibt einen Homomorphismus von der durch
`ss` präsentierten Gruppe in die durch `rs` präsentierte Gruppe. Der Test
`nonzero` besagt, dass kein nichttriviales Normalwort auf das neutrale Element
fällt, dass also der Kern trivial ist. Bei gleicher Codelänge ist der
Homomorphismus dann bijektiv, und die eingesetzten Wörter bilden selbst eine
Präsentation von `ss`.

-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Kein Bitwort `0 < n < 2 ^ rs.length` wird unter `a` zum trivialen Wort. -/
def nonzero (rs : Code) (a : Images) : Bool :=
  (List.range (2 ^ rs.length)).all (fun n => n == 0 || eval (mul rs) a n != 0)

/-- Der boolesche Test als Aussage über den Kern. -/
theorem nonzero_iff {rs : Code} {a : Images} :
    nonzero rs a = true ↔
      ∀ n, n < 2 ^ rs.length → eval (mul rs) a n = 0 → n = 0 := by
  unfold nonzero
  rw [List.all_eq_true]
  constructor
  · intro h n hn h0
    have h1 := h n (List.mem_range.mpr hn)
    simpa [h0] using h1
  · intro h n hn
    by_cases h0 : eval (mul rs) a n = 0
    · have hz : n = 0 := h n (List.mem_range.mp hn) h0
      simp [hz]
    · simp [h0]

/-- Sind die eingesetzten Wörter eine Präsentation gleicher Länge, so ist der
Kerntest erfüllt. -/
theorem nonzero_of_presents {G : Type} [Group G] {rs ss : Code} {xs : List G}
    {a : Images} (hp : Presents rs xs) (hq : Presents ss (substW xs a))
    (he : ss.length = rs.length) : nonzero rs a = true := by
  rw [nonzero_iff]
  intro n hn h0
  have hlt : n < 2 ^ ss.length := by
    rw [he]
    exact hn
  have hw := hp.rels.word_eval a n
  rw [h0, word_zero] at hw
  have h1 : word (substW xs a) n = 1 := hw.symm
  exact Presents.eq_zero_of_word_eq_one hq hlt h1

/-- Ist der durch die Bilder `ys` bestimmte Homomorphismus bijektiv, so
überträgt er die Präsentation auf `ys`. -/
theorem presents_of_bijective_lift {K G : Type} [Group K] [Group G] {ss : Code}
    {zs : List K} {ys : List G} (hz : Presents ss zs) (hrel : Relations ss ys)
    (hbij : Function.Bijective (hz.lift hrel)) : Presents ss ys := by
  have h := hz.map_equiv (MulEquiv.ofBijective (hz.lift hrel) hbij)
  have hmap : zs.map (MulEquiv.ofBijective (hz.lift hrel) hbij) = ys :=
    (List.map_congr_left fun _ _ => rfl).trans (hz.map_lift hrel)
  rw [hmap] at h
  exact h

/-- Ein injektiver Homomorphismus zwischen präsentierten Gruppen gleicher
Codelänge ist bijektiv. -/
theorem bijective_of_injective {K G : Type} [Group K] [Group G] {rs ss : Code}
    {zs : List K} {xs : List G} (hz : Presents ss zs) (hp : Presents rs xs)
    (he : ss.length = rs.length) (f : K →* G) (hf : Function.Injective f) :
    Function.Bijective f := by
  have : Finite G := Finite.of_surjective _ hp.bij.2
  have hcard : Nat.card K = Nat.card G := by
    calc
      Nat.card K = Nat.card (Fin (2 ^ ss.length)) :=
        (Nat.card_congr hz.indexEquiv).symm
      _ = Nat.card (Fin (2 ^ rs.length)) := by rw [he]
      _ = Nat.card G := Nat.card_congr hp.indexEquiv
  exact (Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩

/-- Umkehrung: Eine geprüfte Bilderliste mit bestandenem Kerntest überführt
eine Präsentation von `rs` in eine Präsentation von `ss`. -/
theorem presents_of_nonzero {G : Type} [Group G] {rs ss : Code} {xs : List G}
    {a : Images} (hp : Presents rs xs) (hr : Realizes ss) (hb : Bounded rs)
    (ha : ∀ i ∈ a, i < 2 ^ rs.length) (he : ss.length = rs.length)
    (hm : isMap ss rs a = true) (hn : nonzero rs a = true) :
    Presents ss (substW xs a) := by
  obtain ⟨K, hK, zs, hz⟩ := hr
  have hrel : Relations ss (substW xs a) := Relations.of_isMap hp.rels hm
  -- Der Kern des Homomorphismus wird auf Normalwörtern getestet.
  have hker : ∀ k : K, hz.lift hrel k = 1 → k = 1 := by
    intro k hk
    obtain ⟨m, hmk⟩ := hz.bij.2 k
    have hmk' : word zs m.val = k := hmk
    have h1 : word (substW xs a) m.val = 1 := by
      rw [← hz.lift_word hrel m.val, hmk']
      exact hk
    have h2 : word xs (eval (mul rs) a m.val) = 1 :=
      (hp.rels.word_eval a m.val).trans h1
    have h3 : eval (mul rs) a m.val = 0 :=
      Presents.eq_zero_of_word_eq_one hp (Bounded.eval_lt hb ha m.val) h2
    have hlt : m.val < 2 ^ rs.length := by
      rw [← he]
      exact m.isLt
    have h4 : m.val = 0 := nonzero_iff.mp hn m.val hlt h3
    rw [← hmk', h4, word_zero]
  -- Trivialer Kern liefert Injektivität.
  have hinj : Function.Injective (hz.lift hrel) := by
    intro x y hxy
    have h : hz.lift hrel (x * y⁻¹) = 1 := by
      rw [map_mul, map_inv, hxy, mul_inv_cancel]
    exact mul_inv_eq_one.mp (hker _ h)
  exact presents_of_bijective_lift hz hrel
    (bijective_of_injective hz hp he (hz.lift hrel) hinj)

/-- Für geprüfte Bilderlisten entscheidet der Kerntest genau, ob die
eingesetzten Wörter eine Präsentation bilden. -/
theorem presents_substW_iff_nonzero {G : Type} [Group G] {rs ss : Code}
    {xs : List G} {a : Images} (hp : Presents rs xs) (hr : Realizes ss)
    (hb : Bounded rs) (ha : ∀ i ∈ a, i < 2 ^ rs.length)
    (he : ss.length = rs.length) (hm : isMap ss rs a = true) :
    Presents ss (substW xs a) ↔ nonzero rs a = true :=
  ⟨fun hq => nonzero_of_presents hp hq he,
    fun hn => presents_of_nonzero hp hr hb ha he hm hn⟩

end Gruppen2048.PC.Mark
