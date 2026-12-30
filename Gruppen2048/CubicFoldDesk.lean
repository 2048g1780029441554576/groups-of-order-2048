module

public import Gruppen2048.CubicFoldCover

/-! Ein Eintrag für die Summe über alle Träger. Bei Dimension eins
genügen Rang und Stabilität. Sonst liefert der oberste Eintrag einer
vollständig geprüften Tabelle den Wert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Desk

variable {d m e : ℕ} {P : First d} {ps : Places} {gs : List ℕ}

abbrev Item := List ℕ × ℕ

def Valid (P : First d) (e : ℕ) (u : Item) : Prop :=
  allowedSupport P e (carrier d u.1) ∧ u.2 = highPart P e (carrier d u.1)

theorem line (hg : DualColumns P gs) {x : ℕ}
    (hv : supportCheck d e gs [x] = true) : Valid P e ([x],0) := by
  refine ⟨supportCheck_ok hg hv,?_⟩
  simp only [supportCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hv
  have hr : Module.finrank F (carrier d [x]) = 1 :=
    (carrier_rank d [x]).symm.trans hv.1.2
  exact (ite_eq_left hr).symm

theorem entry (hp : GoodPlaces d m ps) (hg : DualColumns P gs)
    {a : Record} {rows : List Record}
    (hd : 1 < a.basis.length ∧ a.basis.length ≤ e ∧ e - a.basis.length ≤ 5)
    (h : Record.table d m (e - a.basis.length) ps (tests d) gs a.basis (a :: rows) = true) :
    Valid P e (a.basis,a.amount) := by
  have hP := Record.piece_ok hp (tests_cover d) hg hd.2.2 h
  obtain ⟨hr,hs,_⟩ := Record.table_ok hp (tests_cover d) hg hd.2.2 _ h a List.mem_cons_self
  have hn : carrier d a.basis ≠ ⊥ := by
    intro he
    have := Submodule.finrank_eq_zero.mpr he
    have := hd.1
    omega
  refine ⟨⟨hn,hr.le.trans hd.2.1,hs⟩,?_⟩
  change a.amount = highPart P e (carrier d a.basis)
  rw [highPart,hr,ite_eq_right hd.1.ne',hP]

end Gruppen2048.Binary.Third.Pairing.Fold.Desk
