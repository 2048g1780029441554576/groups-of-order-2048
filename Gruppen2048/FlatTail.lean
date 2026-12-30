module

public import Gruppen2048.ChainSeries

/-!
Im Fall II geht jedes Quadrat mindestens zwei Schritte tief. Sobald die
Zielschicht noch vorhanden ist, geht es genau zwei Schritte tief. Die
Kommutatorzeichen an den Stellen i und i+2 sind daher identisch.
-/

@[expose] public section

namespace Gruppen2048.Flat

open scoped commutatorElement
open LastPair ThirdSingle Chain

variable {G : Type} [Group G] {i : ℕ}

def Skip (G : Type) [Group G] (i : ℕ) : Prop :=
  ∀ x ∈ series G i, x^2 ∈ series G (i+2)

def Line (G : Type) [Group G] (i : ℕ) : Prop :=
  Nat.card (series G i) = Nat.card (series G (i+1)) * 2

theorem br_second {x y : G} (hx : x ∈ series G i) (hy : y ∈ series G 2) :
    ⁅x,y⁆ ∈ series G (i+3) := by
  let N := series G (i+3)
  let q := QuotientGroup.mk' N
  have hx' : q x ∈ series (G ⧸ N) i :=
    (mem_map_iff (series_antitone (Nat.le_add_right i 3)) x).mpr hx
  have hy' : q y ∈ series (G ⧸ N) 2 :=
    (mem_map_iff (series_antitone (by omega : 2 ≤ i+3)) y).mpr hy
  have hh := comm_second ((series_quotient_eq_bot_iff N (i+3)).mpr le_rfl) ⟨_,hx'⟩ _ hy'
  apply (QuotientGroup.eq_one_iff _).mp
  change q ⁅x,y⁆ = 1
  rw [map_commutatorElement]
  exact hh.symm.commutator_eq

theorem sq_br (x y : G) : ⁅x^2,y⁆ = ⁅⁅x,y⁆,x⁆⁻¹ * ⁅x,y⁆^2 := by
  simp [commutatorElement_def, sq, mul_assoc]

theorem Skip.next (s : Skip G i) (hi : 1 ≤ i) : Skip G (i+1) := by
  let K : Subgroup G := {
    carrier := {u | u ∈ series G (i+1) ∧ u^2 ∈ series G (i+3)}
    one_mem' := ⟨one_mem _, by rw [one_pow]; exact one_mem _⟩
    inv_mem' := fun {x} hx => ⟨inv_mem hx.1,by rw [inv_pow]; exact inv_mem hx.2⟩
    mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1,
      (mul_sq_mem (br_first hy.1 (series_antitone (by omega : 1 ≤ i+1) hx.1))).mpr
        (mul_mem hx.2 hy.2)⟩ }
  have hk : series G (i+1) ≤ K := by
    apply (generated K).mpr
    refine ⟨fun u => ⟨square_mem u,sq_mem (s _ u.property)⟩,?_⟩
    intro u g
    refine ⟨bracket_mem u g,?_⟩
    have hh := br_mem (s _ u.property) g
    rw [sq_br] at hh
    exact ((series G (i+3)).mul_mem_cancel_left (inv_mem
      (br_first (bracket_mem u g) (series_antitone hi u.property)))).mp hh
  exact fun _ hx => (hk hx).2

theorem Skip.later (s : Skip G 2) (hi : 2 ≤ i) : Skip G i := by
  induction i, hi using Nat.le_induction with
  | base => exact s
  | succ i hi ih => exact ih.next (by omega)

variable [Finite G]

theorem Line.index (l : Line G i) : (series G (i+1)).relIndex (series G i) = 2 := by
  have h := Subgroup.relIndex_mul_card (series G (i+1)) (series G i)
  rw [inf_eq_left.mpr (series_antitone (Nat.le_succ i)),show Nat.card (series G i) =
    Nat.card (series G (i+1)) * 2 from l,mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

theorem Line.strict (l : Line G i) : ¬series G i ≤ series G (i+1) := by
  intro h
  have hh := l.index
  rw [Subgroup.relIndex_eq_one.mpr h] at hh
  contradiction

theorem Line.br_out (l : Line G i) (l' : Line G (i+1)) (s : Skip G i)
    {x : G} (hx : x ∈ series G i) (hn : x ∉ series G (i+1)) :
    ∃ g : G, ⁅x,g⁆ ∉ series G (i+2) := by
  by_contra! h
  apply l'.strict
  apply (generated _).mpr
  refine ⟨fun u => s _ u.property,?_⟩
  intro u g
  by_cases hu : u.val ∈ series G (i+1)
  · exact br_mem hu g
  have hm := br_mem (mul_mem_of_index l.index hx u.property hn hu) g
  rw [commutatorElement_mul_left_eq_conj_mul,
    (series G (i+2)).mul_mem_cancel_right (h g)] at hm
  have hh := (inferInstance : (series G (i+2)).Normal).conj_mem _ hm x⁻¹
  simpa [mul_assoc] using hh

theorem Skip.first (s : Skip G 2) (l : Line G 2) (l' : Line G 3) : Skip G 1 := by
  intro w hw
  by_contra hn
  obtain ⟨g,hg⟩ := l.br_out l' s (sq_mem hw) hn
  rw [sq_br] at hg
  exact hg (mul_mem (inv_mem (br_first (br_mem hw g) hw)) (s _ (br_mem hw g)))

theorem exists_square (two : Line G 2) (hi : 2 ≤ i) (l : Line G (i+2)) :
    ∃ x ∈ series G i, x^2 ∉ series G (i+3) := by
  let N := series G (i+3)
  by_contra! h
  have he := quotient_index (N := N) (i := 2) two (series_antitone (by omega : 3 ≤ i+3))
  have hs := quotient_exp (N := N) (i := i) fun u => h _ u.property
  have hz : squares (G ⧸ N) i ≤ ⊥ := squares_le (fun u => hs u)
  have ht := two_step hi ((series_quotient_eq_bot_iff N (i+3)).mpr le_rfl) he
  exact l.strict ((series_quotient_eq_bot_iff N (i+2)).mp (eq_bot_iff.mpr (ht.trans hz)))

theorem Skip.square_iff (s : Skip G 2) (two : Line G 2) (hi : 2 ≤ i)
    (l : Line G i) (l' : Line G (i+2)) {x : G} (hx : x ∈ series G i) :
    x^2 ∈ series G (i+3) ↔ x ∈ series G (i+1) := by
  refine ⟨fun h => ?_,fun h => s.later (by omega : 2 ≤ i+1) _ h⟩
  by_contra hn
  obtain ⟨y,hy,hy'⟩ := exists_square two hi l'
  have hy0 : y ∉ series G (i+1) := fun h => hy' (s.later (by omega : 2 ≤ i+1) _ h)
  have hm := mul_mem_of_index l.index hx hy hn hy0
  have hh := s.later (by omega : 2 ≤ i+1) _ hm
  rw [mul_sq_mem (br_second hy (series_antitone hi hx)),
    (series G (i+3)).mul_mem_cancel_left h] at hh
  exact hy' hh

/-- Der Kommutator mit x und der mit x² lesen dasselbe Zeichen. -/
theorem Skip.alternate (s : Skip G 2) (two : Line G 2) (hi : 2 ≤ i)
    (l : Line G (i+1)) (l' : Line G (i+3)) {x : G} (hx : x ∈ series G i) (g : G) :
    ⁅x^2,g⁆ ∈ series G (i+4) ↔ ⁅x,g⁆ ∈ series G (i+2) := by
  rw [sq_br,(series G (i+4)).mul_mem_cancel_left
    (inv_mem (br_second (br_mem hx g) (series_antitone hi hx)))]
  exact s.square_iff two (by omega : 2 ≤ i+1) l l' (br_mem hx g)

end Gruppen2048.Flat
