module

public import Gruppen2048.PcBasisFactors
public import Gruppen2048.PcBasisCover

/-!
# Kandidaten für Maskenbasen

Eine abdeckende Liste guter Basen liefert zu jeder Gruppe der passenden
Gestalt eine Basis aus der Liste, durch die die Gruppe beschrieben wird.
Geprüfte Wechsel der Elternerzeuger verschieben eine solche Beschreibung
von einer Basis auf eine andere.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Stimmt eine Familie mit den Einträgen einer Liste überein, so sind ihre
Maskenlinien genau die nichtleeren Teilsummen dieser Liste. -/
theorem BasisCover.maskLines_eq_tail {k : ℕ} {d : Fin k → ℕ} {l : List ℕ}
    (hk : l.length = k) (hd : ∀ i, d i = l.get (Fin.cast hk.symm i)) :
    maskLines d = (combos l).tail := by
  subst hk
  have he : d = l.get := funext hd
  rw [he, maskLines_get]

/-- Liegen alle Einträge einer Liste im Raum der Familie `d` und ist die Null
keine nichtleere Teilsumme, so liegen alle nichtleeren Teilsummen im Raum. -/
theorem BasisCover.tail_subset_maskLines {k : ℕ} {d : Fin k → ℕ} {bs : List ℕ}
    (hs : ∀ y ∈ bs, y ∈ maskLines d) (hz : 0 ∉ (combos bs).tail) :
    ∀ x ∈ (combos bs).tail, x ∈ maskLines d := by
  have hlen : (List.ofFn d).length = k := by simp
  have he : maskLines d = (combos (List.ofFn d)).tail :=
    BasisCover.maskLines_eq_tail hlen (fun i => by simp)
  rw [he] at hs ⊢
  exact tail_combos_subset hs hz

/-- Jede Gruppe der passenden Gestalt, deren Elternquotient den Code `rs`
besitzt, wird durch eine Basis aus der abdeckenden Liste beschrieben. -/
theorem BasisCover.candidates {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code} {k : ℕ}
    {vs : List ℕ} {rows : List (List ℕ)} (h : BasisCover k vs rows) (hv : viable rs t = vs)
    (hw : ∀ bs ∈ rows, GoodBasis k vs bs) {G : Type} [Group G] [Finite G]
    (hg : HasShape G (p ++ [k])) (hpos : 0 < p.length) (hr : Ready p t rs)
    (hc : HasCode (G ⧸ series G p.length) rs) :
    ∃ bs ∈ rows, HasBasis p k G (rs,bs) := by
  obtain ⟨xs,hp⟩ := hc
  let φ := QuotientGroup.mk' (series G p.length)
  have hk : Nat.card φ.ker = 2^k := by
    rw [show φ.ker = series G p.length from QuotientGroup.ker_mk' _]
    exact hg.last_layer.1
  -- Das Maskenmodell der Erweiterung über dem Elternquotienten.
  obtain ⟨d,hn,_,K,_,_,ψ,e,he,hd⟩ := hg.realized_masks hg.layer_parent φ
    (QuotientGroup.mk'_surjective _) hk hp hr
  have ht := List.all_eq_true.mp ((hd.shape_iff hp hg.layer_parent hr).mp (hg.iso e))
  have hz : 0 ∉ maskLines d := fun h0 => Bool.false_ne_true
    ((test_zero hp hg.layer_parent hr hpos).symm.trans (ht 0 h0))
  subst vs
  -- Die Abdeckung liefert eine Basis innerhalb des Maskenraums.
  obtain ⟨bs,hm,hs⟩ := h d hz fun x hx =>
    List.mem_filter.mpr ⟨(hd.line hp hr.1 hn hx).1,ht x hx⟩
  have hzero : 0 ∉ (combos bs).tail :=
    (hw bs hm).zero_not_mem hp hg.layer_parent hpos hr
  have hsub : ∀ x ∈ (combos bs).tail, x ∈ maskLines d :=
    BasisCover.tail_subset_maskLines hs hzero
  -- Der Isomorphismus auf das Modell ist mit den Projektionen verträglich.
  have hcomp : ψ.comp e.toMonoidHom = φ := by
    refine MonoidHom.ext fun x => ?_
    exact he x
  -- Alle Teilsummen der Basis sind Faktoren des Modells und damit auch von `G`.
  have hline : ∀ a ∈ (combos bs).tail,
      HasLine (ψ.comp e.toMonoidHom) rs xs a := by
    intro a ha
    have hla : HasLine ψ rs xs a := (hd.line hp hr.1 hn (hsub a ha)).2
    exact hla.precomp e.toMonoidHom (fun _ => rfl)
  rw [hcomp] at hline
  exact ⟨bs,hm,G ⧸ series G p.length,inferInstance,hg.layer_parent,φ,xs,
    QuotientGroup.mk'_surjective _,hk,hp,hline⟩

/-- Ein geprüfter Wechsel der Elternerzeuger, dessen Wirkung die Teilsummen
von `bs` auf die Teilsummen von `cs` führt, ersetzt die Basis `bs` durch `cs`. -/
theorem HasBasis.slide {p : List ℕ} {k : ℕ} {G : Type} [Group G] {rs : Code}
    {bs cs : List ℕ} {g pre : Mark.Images} {a : List (ℕ × ℕ)}
    (h : HasBasis p k G (rs,bs)) (hb : Bounded rs) (hg : Mark.quickMap rs rs g pre = true)
    (ha : Mark.LineAction rs g a) (hc : Mark.carries a (combos bs).tail (combos cs).tail = true) :
    HasBasis p k G (rs,cs) := by
  obtain ⟨H,_,hh,φ,xs,hφ,hk,hp,hl⟩ := h
  have hs : SupportsLines φ rs (combos bs).tail := ⟨xs,hp,hl⟩
  -- Nur die Erzeugerliste der Elterngruppe ändert sich, die Projektion bleibt.
  obtain ⟨ys,hy,hly⟩ := hs.step hb hg ha hc
  exact ⟨H,inferInstance,hh,φ,ys,hφ,hk,hy,hly⟩

end Gruppen2048.PC
