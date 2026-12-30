module

public import Gruppen2048.CubicFoldCover

/-! Die Zahl aller Unterräume fester Dimension eines endlichen
Vektorraums über dem Körper mit zwei Elementen. Jeder Unterraum ist
unter der Identität stabil. Daher liefert die Zählung der stabilen
Unterräume bis zu einer Schranke, angewandt auf die Einheitsspalten,
durch Differenzbildung die Zahl der Unterräume genau einer Dimension. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Flat

open Gruppen2048.Binary.Third.Interval

/-! ### Aufspaltung nach der obersten Stufe -/

/-- Die Elemente bis zur Stufe `s` und die Elemente genau der Stufe
`s+1` ergeben zusammen die Elemente bis zur Stufe `s+1`. -/
def join {A : Type} (g : A → ℕ) (s : ℕ) :
    {x : A // g x ≤ s} ⊕ {x : A // g x = s+1} → {x : A // g x ≤ s+1}
  | .inl x => ⟨x.1, Nat.le_succ_of_le x.2⟩
  | .inr x => ⟨x.1, Nat.le_of_eq x.2⟩

theorem join_bijective {A : Type} (g : A → ℕ) (s : ℕ) :
    Function.Bijective (join g s) := by
  constructor
  · rintro (⟨a,ha⟩ | ⟨a,ha⟩) (⟨b,hb⟩ | ⟨b,hb⟩) h
    · have hv := congrArg Subtype.val h
      change a = b at hv
      subst hv
      rfl
    · have hv := congrArg Subtype.val h
      change a = b at hv
      subst hv
      exfalso
      omega
    · have hv := congrArg Subtype.val h
      change a = b at hv
      subst hv
      exfalso
      omega
    · have hv := congrArg Subtype.val h
      change a = b at hv
      subst hv
      rfl
  · rintro ⟨a,ha⟩
    by_cases h : g a ≤ s
    · exact ⟨.inl ⟨a,h⟩, rfl⟩
    · exact ⟨.inr ⟨a, by omega⟩, rfl⟩

/-- Zählung bis zur Stufe `s+1` als Summe zweier disjunkter Teile. -/
theorem level_split {A : Type} [Finite A] (g : A → ℕ) (s : ℕ) :
    Nat.card {x : A // g x ≤ s+1} =
      Nat.card {x : A // g x ≤ s} + Nat.card {x : A // g x = s+1} := by
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective (join g s) (join_bijective g s))).symm

/-- Ein endlicher Raum hat nur endlich viele Unterräume. -/
theorem finite_submodules (V : Type) [AddCommGroup V] [Module F V] [Finite V] :
    Finite (Submodule F V) := by
  refine Finite.of_injective (β := V → Prop) (fun L x => x ∈ L) ?_
  intro L M h
  exact Submodule.ext fun x => iff_of_eq (congrFun h x)

/-! ### Einheitsspalten -/

/-- Die Spalten der Einheitsmatrix als Binärwörter. -/
def axes (m : ℕ) : List ℕ := (List.range m).map fun i => 2^i

theorem axes_length (m : ℕ) : (axes m).length = m := by
  simp [axes]

theorem axes_get {m : ℕ} (p : Fin m) : (axes m)[p.val]! = 2^p.val := by
  have hp : p.val < (axes m).length := by
    rw [axes_length]
    exact p.isLt
  rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hp,Option.getD_some]
  simp [axes]

/-- Die Einheitsspalten stellen in jeder Koordinatenwahl die Identität dar. -/
theorem axes_ok {V : Type} [AddCommGroup V] [Module F V] {m : ℕ}
    (C : V ≃ₗ[F] Vec m) :
    Represents C (LinearMap.id : V →ₗ[F] V) (axes m) := by
  refine ⟨axes_length m,?_,?_⟩
  · intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hi)
  · intro p
    rw [axes_get p,LinearMap.id_apply,LinearEquiv.apply_symm_apply]
    exact (deltaWords_unpack_pow p).symm

/-! ### Zählung der Unterräume -/

/-- Zahl aller Unterräume der Dimension höchstens `r`. Die Schranke darf
durch `min r m` ersetzt werden, weil kein Unterraum eine größere
Dimension als `m` hat; der Fall `r > m` ist damit eingeschlossen. -/
theorem count_upTo {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {m r : ℕ} (C : V ≃ₗ[F] Vec m) (h : min r m ≤ 5) :
    stableCount m (min r m) (axes m) =
      Nat.card {L : Submodule F V // Module.finrank F L ≤ r} := by
  have hm : Module.finrank F V = m := C.finrank_eq.trans (finrank_vec_frames m)
  have hi : Function.Injective (LinearMap.id : V →ₗ[F] V) := fun _ _ hx => hx
  rw [stableCount_eq C (LinearMap.id : V →ₗ[F] V) hi (axes_ok C) h]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun L => ?_)
  constructor
  · intro hL
    exact hL.2.trans (min_le_left r m)
  · intro hL
    exact ⟨fun _ hx => hx, le_min hL ((Submodule.finrank_le L).trans hm.le)⟩

/-- Zahl aller Unterräume der Dimension genau `r+1` als Differenz. -/
theorem card_succ {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]
    [Finite V] {m r : ℕ} (C : V ≃ₗ[F] Vec m) (h : min (r+1) m ≤ 5) :
    Nat.card {L : Submodule F V // Module.finrank F L = r+1} =
      stableCount m (min (r+1) m) (axes m) - stableCount m (min r m) (axes m) := by
  have hr : min r m ≤ 5 := by omega
  have := finite_submodules V
  have hl : Nat.card {L : Submodule F V // Module.finrank F L ≤ r+1} =
      Nat.card {L : Submodule F V // Module.finrank F L ≤ r} +
        Nat.card {L : Submodule F V // Module.finrank F L = r+1} :=
    level_split (fun L : Submodule F V => Module.finrank F L) r
  rw [count_upTo C h,count_upTo C hr,hl,Nat.add_sub_cancel_left]

/-- Berechenbare Zahl der Unterräume der Dimension `r` in Dimension `m`. -/
def number (m r : ℕ) : ℕ :=
  stableCount m (min r m) (axes m) -
    (if r=0 then 0 else stableCount m (min (r-1) m) (axes m))

/-- Die Zahl aller Unterräume der Dimension `r` ist `number m r`. -/
theorem card_eq {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]
    [Finite V] {m r : ℕ} (C : V ≃ₗ[F] Vec m) (h : min r m ≤ 5) :
    Nat.card {L : Submodule F V // Module.finrank F L = r} = number m r := by
  cases r with
  | zero =>
    -- Dimension null ist dasselbe wie Dimension höchstens null.
    rw [number,ite_eq_left rfl,Nat.sub_zero,count_upTo C h]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun L => ?_)
    constructor
    · intro hL
      exact Nat.le_of_eq hL
    · intro hL
      exact Nat.eq_zero_of_le_zero hL
  | succ s =>
    have hp : s + 1 - 1 = s := Nat.add_sub_cancel _ _
    have hn : ¬ s + 1 = 0 := by omega
    rw [number,ite_eq_right hn,hp]
    exact card_succ C h

end Gruppen2048.Binary.Third.Pairing.Fold.Flat
