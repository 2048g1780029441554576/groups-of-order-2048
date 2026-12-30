module

public import Gruppen2048.LayerOrbTest

/-! Schnelle Trennmerkmale für große Tabellen. An frei gewählten
Summen von Erzeugern wird nur auf Null getestet. Verschiedene Marken
beweisen die Verschiedenheit zweier Ebenen. Die Umkehrung wird nirgends
benötigt, die Wahl der Teststellen ist daher unkritisch. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Wide

variable {d e h k : ℕ} {a b : Ops d e h} {P : First d} {Q : First e}
    {Z : First h} {A B : Datum d e h}

abbrev Points := List (List (ℕ × ℕ × ℕ))

def Ops.mark (a : Ops d e h) (p : End d) (q : End e) (l : Points) : ℕ :=
  l.foldr (fun s t => 2*t + if ∀ i, a.eval p q s i = 0 then 1 else 0) 0

def Ops.start (a : Ops d e h) (l : Points) := a.mark LinearMap.id LinearMap.id l

theorem Ops.Maps.mark (m : a.Maps b P.toLinearMap Q.toLinearMap Z.toLinearMap)
    (l : Points) : a.start l = b.mark P.toLinearMap Q.toLinearMap l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have hv : Z.toLinearMap (a.eval LinearMap.id LinearMap.id s) =
        b.eval P.toLinearMap Q.toLinearMap s := by
      simp only [eval,LinearMap.id_apply,map_list_sum,List.map_map,Function.comp_def,map_add,m.1,m.2]
    have hi : (∀ i, a.eval LinearMap.id LinearMap.id s i = 0) ↔
        (∀ i, b.eval P.toLinearMap Q.toLinearMap s i = 0) := by
      rw [← hv]
      exact ⟨fun h i => congrFun ((congrArg Z (show a.eval _ _ s = 0 from funext h)).trans
        (map_zero Z)) i,fun h i => congrFun (Z.injective ((funext h).trans (map_zero Z).symm)) i⟩
    simp only [start,Ops.mark,List.foldr_cons,hi] at ih ⊢
    rw [ih]

theorem lower_mark (l : Points) (hg : A.Admits B (P,Q,Z)) :
    (low A).start l = (low B).mark P.toLinearMap Q.toLinearMap l :=
  Ops.Maps.mark (Z := Z) ⟨hg.square_eq,hg.action_eq⟩ l

theorem upper_mark (l : Points) {b : Next A k} {c : Next B k}
    (hg : A.Admits B (P,Q,Z)) (hl : Link ⟨A,b⟩ ⟨B,c⟩ P) :
    (high ⟨A,b⟩).start l = (high ⟨B,c⟩).mark P.toLinearMap Z.toLinearMap l := by
  obtain ⟨Q',Z',U,h',ht,hc⟩ := hl
  obtain rfl : Q' = Q := middle_match_unique _ _ _ _ _ h'.quad_eq hg.quad_eq
  have he : Z' = Z := LinearEquiv.toLinearMap_injective (solve_values_ext A.full
    (fun w => (h'.square_eq w).trans (hg.square_eq w).symm)
    (fun x w => (h'.action_eq x w).trans (hg.action_eq x w).symm))
  subst Z'
  exact Ops.Maps.mark (Z := lin U) ⟨fun w => congrArg Multiplicative.toAdd (ht w),
    fun x w => congrArg Multiplicative.toAdd (hc x w)⟩ l

/-- Prüfung vorgegebener Spalten von Q und Z, einmal je U und P. -/
theorem admit_columns {p : End d} {q : End e} {z : End h} (hp : P.toLinearMap = p)
    (hq : ∀ x, q (quad A.s x) = quad B.s (p x))
    (ht : (low A).Check (low B) p q z) :
    ∃ (R : First e) (T : First h), A.Admits B (P,R,T) ∧ R.toLinearMap = q ∧ T.toLinearMap = z := by
  subst p
  have hs := middleMatch_surjective A.s B.s P q hq
  have hm := (Ops.maps_iff ..).mpr ht
  exact ⟨LinearEquiv.ofBijective q ⟨Finite.injective_iff_surjective.mpr hs,hs⟩,
    LinearEquiv.ofBijective z (hm.bijective P.surjective hs),⟨hq,hm.1,hm.2⟩,rfl,rfl⟩

#print axioms upper_mark
#print axioms lower_mark
#print axioms admit_columns

end Gruppen2048.Binary.Fourth.Layer.Orb
