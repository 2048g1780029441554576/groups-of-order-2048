module

public import Gruppen2048.CubicPlaneMass

/-! Die Anzahl der festen Linien mit vorgegebener Trägerform als Summe
über die möglichen zweiten Linearformen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

variable {d : ℕ}

/-- Die Kardinalität eines Teiltyps ist die Summe seiner Indikatorfunktion.
Die Entscheidbarkeit ist ein explizites Argument, damit sie durch
Unifikation bestimmt wird. -/
theorem lineCount_card_subtype {α : Type*} [Fintype α] (p : α → Prop)
    (h : DecidablePred p) :
    Nat.card {a : α // p a} = ∑ a : α, if p a then (1 : ℕ) else 0 := by
  first
    | rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    | (rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simp)

/-- Für die Identität sind die Fixbedingungen einer Linie stets erfüllt. -/
theorem lineCount_one (l b : Covec d) (hb : b ≠ 0) (hl : b ≠ l) :
    pullForm (1 : First d) l = l ∧
      (pullForm (1 : First d) b = b ∨ pullForm (1 : First d) b = b + l) := by
  first
    | exact (lineTensor_fixed (1 : First d) l b hb hl).mp (actLine_move_one l b)
    | exact ⟨LinearMap.ext fun _ => rfl, Or.inl (LinearMap.ext fun _ => rfl)⟩

/-- Die Linie zu zwei Linearformen in normierter Lage. -/
noncomputable def lineCountMk (l b : Covec d) (hb : b ≠ 0) (hl : b ≠ l)
    (hs : covecCode b ≤ covecCode (b + l)) : Line d where
  l := l
  b := b
  nz := hb
  ne := hl
  small := hs
  fixed := (lineCount_one l b hb hl).1
  stable := (lineCount_one l b hb hl).2

/-- Eine Linie ist durch ihre beiden Linearformen bestimmt. -/
theorem lineCount_ext {u v : Line d} (hl : u.l = v.l) (hb : u.b = v.b) :
    u = v := by
  apply LineKey.tensor_inj
  change lineTensor u.l u.b = lineTensor v.l v.b
  rw [hl, hb]

/-- Eine Linie ist genau dann fest, wenn ihre Trägerform fest ist und ihre
zweite Form bis auf die Trägerform erhalten bleibt. -/
theorem lineCount_fixed_iff (P : First d) (u : Line d) :
    actLine P u = u ↔
      pullForm P u.l = u.l ∧
        (pullForm P u.b = u.b ∨ pullForm P u.b = u.b + u.l) :=
  (actLine_eq_iff P u u).trans (lineTensor_fixed P u.l u.b u.nz u.ne)

/-- Die Bedingungen an die zweite Form einer festen Linie mit Trägerform `l`. -/
theorem lineCount_condition (P : First d) (l : Covec d) (u : Line d)
    (hl : u.l = l) (hu : actLine P u = u) :
    u.b ≠ 0 ∧ u.b ≠ l ∧ covecCode u.b ≤ covecCode (u.b + l) ∧
      pullForm P l = l ∧ (pullForm P u.b = u.b ∨ pullForm P u.b = u.b + l) := by
  subst hl
  exact ⟨u.nz, u.ne, u.small, (lineCount_fixed_iff P u).mp hu⟩

/-- Die festen Linien mit Trägerform `l` entsprechen genau den zulässigen
zweiten Linearformen. -/
noncomputable def lineCountEquiv (P : First d) (l : Covec d) :
    {u : Line d // u.l = l ∧ actLine P u = u} ≃
      {b : Covec d // b ≠ 0 ∧ b ≠ l ∧ covecCode b ≤ covecCode (b + l) ∧
        pullForm P l = l ∧ (pullForm P b = b ∨ pullForm P b = b + l)} where
  toFun u := ⟨u.val.b, lineCount_condition P l u.val u.property.1 u.property.2⟩
  invFun b :=
    ⟨lineCountMk l b.val b.property.1 b.property.2.1 b.property.2.2.1, rfl,
      (lineCount_fixed_iff P
        (lineCountMk l b.val b.property.1 b.property.2.1 b.property.2.2.1)).mpr
          b.property.2.2.2⟩
  left_inv u := Subtype.ext (lineCount_ext u.property.1.symm rfl)
  right_inv _ := Subtype.ext rfl

open scoped Classical

/-- Die Anzahl der festen Linien mit Trägerform `l` als Summe über alle
Linearformen. -/
theorem fixed_lines_sum (P : First d) (l : Covec d) [Fintype (Covec d)] :
    Nat.card {u : Line d // u.l = l ∧ actLine P u = u} =
      ∑ b : Covec d,
        if (b ≠ 0 ∧ b ≠ l ∧ covecCode b ≤ covecCode (b+l) ∧
          pullForm P l = l ∧ (pullForm P b = b ∨ pullForm P b = b+l))
        then (1:ℕ) else 0 := by
  refine (Nat.card_congr (lineCountEquiv P l)).trans ?_
  exact lineCount_card_subtype _ _

end Gruppen2048.Binary.Third.Plane
