module

public import Gruppen2048.LayerOrbMarks

/-! Die Bilder der Vertreter müssen nicht selbst als zusätzliche Rahmen
vorliegen. Pro gewünschtem Bild genügen ein Vertreter, ein Wechsel und
eine auf Nulltests beruhende Marke. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Wide

variable {d e h k n : ℕ} {I J : Type} {a : I → Frame d e h k} {A : Datum d e h}
    {s : Family d e}

theorem Over.sweep [Finite J] (b : J → Datum d e h)
    (P : J → First d) (Q : J → First e)
    (hq : ∀ i x, Q i (quad s x) = quad (b i).s (P i x))
    (l : Points) (code : J → ℕ)
    (hc : ∀ i, (low (b i)).mark (P i).toLinearMap (Q i).toLinearMap l = code i)
    (hi : Function.Injective code)
    (hd : Module.finrank F (solveSpace s) ≤ n) (hm : grass n h ≤ Nat.card J)
    (hw : ∀ i, Above a (b i)) : Over a s := by
  choose U Z hz using fun i => lift_parent s (b i) (P i) (Q i) (hq i)
  have he (i : J) : (low (datum (U i))).start l = code i :=
    (lower_mark l (hz i)).trans (hc i)
  have inj : Function.Injective U := by
    intro i j hij
    apply hi
    rw [← he,← he,hij]
  intro V
  have hh : Nat.card (Planes s h) ≤ Nat.card J := by
    rw [planes_card s h (datum V).solve_bound]
    exact (grass_mono hd h).trans hm
  obtain ⟨i,rfl⟩ := saturate _ inj hh V
  exact (hw i).transport (hz i)

theorem Above.sweep [Finite J] (b : J → Next A k)
    (P : J → First d) (Q : J → First e) (Z : J → First h)
    (hg : ∀ i, A.Admits A (P i,Q i,Z i))
    (l : Points) (code : J → ℕ)
    (hc : ∀ i, (high ⟨A,b i⟩).mark (P i).toLinearMap (Z i).toLinearMap l = code i)
    (hi : Function.Injective code)
    (hd : Module.finrank F (allowed A) ≤ n) (hm : grass n k ≤ Nat.card J)
    (hw : ∀ i, ∃ j R, Link ⟨A,b i⟩ (a j) R) : Above a A := by
  apply Above.enumerate (fun i => pull (hg i) (b i)) hd hm
  · intro i j he
    have eq (t : J) : (high ⟨A,pull (hg t) (b t)⟩).start l = code t :=
      (upper_mark l (hg t) (pull_link (hg t) (b t))).trans (hc t)
    apply hi
    rw [← eq,← eq]
    exact upper_mark l (P := 1) (Q := 1) (Z := 1) (Datum.Admits.refl _) he
  · intro i
    obtain ⟨j,R,hr⟩ := hw i
    exact ⟨j,_,(pull_link (hg i) (b i)).trans hr⟩

/-- Zum Trennen innerhalb eines U-Blocks genügen die Marken unter den
aktiven Wechseln, die sich auf das feste U heben. -/
theorem separate_top {G : Type} {r m : ℕ} {E : Split d r m} {u : G → First r}
    (b : I → Next A k) (D : BlockData A.s E u) (hu : Supported E A.s)
    (v : J → G) (Q : J → First e) (Z : J → First h)
    (hg : ∀ j, A.Admits A (rep E u (v j),Q j,Z j))
    (hall : ∀ g, LowerLink A A (rep E u g) → ∃ j, v j = g)
    (l : Points)
    (hs : ∀ i j t, (high ⟨A,b i⟩).start l =
       (high ⟨A,b j⟩).mark (rep E u (v t)).toLinearMap (Z t).toLinearMap l → i = j)
    (i j : I) (P : First d) (hl : Link ⟨A,b i⟩ ⟨A,b j⟩ P) : i = j := by
  obtain ⟨g,hg'⟩ := upper_blocks (a := ⟨A,b i⟩) (b := ⟨A,b j⟩) D rfl hu hl
  have h : LowerLink A A (rep E u g) := by
    obtain ⟨q,z,_,h,_,_⟩ := hg'
    exact ⟨q,z,h⟩
  obtain ⟨t,rfl⟩ := hall g h
  exact hs i j t (upper_mark l (hg t) hg')

#print axioms Over.sweep
#print axioms Above.sweep
#print axioms separate_top

end Gruppen2048.Binary.Fourth.Layer.Orb
