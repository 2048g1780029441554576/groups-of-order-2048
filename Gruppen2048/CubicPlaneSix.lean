module

public import Gruppen2048.CubicPlaneKeys
public import Mathlib.SetTheory.Cardinal.Finite

/-! Jeder reine Schlüssel besitzt genau sechs geordnete Beschreibungen.

Die Beschreibungen mit festem Schlüssel entsprechen den geordneten Paaren
verschiedener, von null verschiedener Elemente der aufgespannten Ebene. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

open Intrinsic

variable {d : ℕ} {P : First d}

/-- Die drei von null verschiedenen Elemente der Ebene einer reinen Beschreibung. -/
def Pure.point (a : Pure P) : Fin 3 → Covec d
  | 0 => a.l
  | 1 => a.g
  | 2 => a.l + a.g

/-- Alle drei Punkte liegen in der aufgespannten Ebene. -/
theorem Pure.point_mem (a : Pure P) (i : Fin 3) :
    a.point i ∈ Submodule.span F ({a.l,a.g} : Set (Covec d)) := by
  have hl : a.l ∈ Submodule.span F ({a.l,a.g} : Set (Covec d)) :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hg : a.g ∈ Submodule.span F ({a.l,a.g} : Set (Covec d)) :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hs := Submodule.add_mem _ hl hg
  match i with
  | 0 => exact hl
  | 1 => exact hg
  | 2 => exact hs

/-- Keiner der drei Punkte ist null. -/
theorem Pure.point_ne (a : Pure P) (i : Fin 3) : a.point i ≠ 0 := by
  have hs : a.l + a.g ≠ 0 := by
    intro h
    have ht : a.l + a.g = a.g + a.g := h.trans (planeCycle_twice a.g).symm
    exact a.ne (add_right_cancel ht)
  match i with
  | 0 => exact a.hl
  | 1 => exact a.hg
  | 2 => exact hs

/-- Die drei Punkte sind paarweise verschieden. -/
theorem Pure.point_inj (a : Pure P) : Function.Injective a.point := by
  have h01 : a.l ≠ a.g := a.ne
  have h02 : a.l ≠ a.l + a.g := by
    intro h
    have ht : a.l + a.g = a.l + 0 := h.symm.trans (add_zero _).symm
    exact a.hg (add_left_cancel ht)
  have h12 : a.g ≠ a.l + a.g := by
    intro h
    have ht : a.l + a.g = 0 + a.g := h.symm.trans (zero_add _).symm
    exact a.hl (add_right_cancel ht)
  intro i j h
  match i, j, h with
  | 0, 0, _ => rfl
  | 0, 1, h => exact (h01 h).elim
  | 0, 2, h => exact (h02 h).elim
  | 1, 0, h => exact (h01 h.symm).elim
  | 1, 1, _ => rfl
  | 1, 2, h => exact (h12 h).elim
  | 2, 0, h => exact (h02 h.symm).elim
  | 2, 1, h => exact (h12 h.symm).elim
  | 2, 2, _ => rfl

/-- Jedes von null verschiedene Element der Ebene ist einer der drei Punkte. -/
theorem Pure.point_surj (a : Pure P) {m : Covec d}
    (hm : m ∈ Submodule.span F ({a.l,a.g} : Set (Covec d))) (h0 : m ≠ 0) :
    ∃ i, a.point i = m := by
  rcases planeChange_cases a.l a.g m hm with h | h | h | h
  · exact (h0 h).elim
  · exact ⟨0,h.symm⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨2,h.symm⟩

/-- Die Beschreibung zu einem geordneten Paar verschiedener Punkte. Der zweite
Index durchläuft über `succAbove` genau die vom ersten verschiedenen Indizes. -/
def Pure.pair (a : Pure P) (x : Fin 3 × Fin 2) : Pure P where
  l := a.point x.1
  g := a.point (x.1.succAbove x.2)
  b := a.b
  hl := a.point_ne _
  hg := a.point_ne _
  ne := fun h => Fin.succAbove_ne x.1 x.2 (a.point_inj h).symm
  hb := a.hb
  fixed := by
    have h := pureTensor_same a.l a.g (a.point x.1) (a.point (x.1.succAbove x.2)) a.b
      (a.point_ne _) (a.point_ne _)
      (fun h => Fin.succAbove_ne x.1 x.2 (a.point_inj h).symm)
      (a.point_mem _) (a.point_mem _)
    rw [h]
    exact a.fixed

/-- Der Übergang zu einem anderen Punktepaar ändert den Schlüssel nicht. -/
theorem Pure.pair_key (a : Pure P) (x : Fin 3 × Fin 2) : (a.pair x).key = a.key :=
  ((Pure.key_eq a (a.pair x)).mpr ⟨a.point_mem _,a.point_mem _,rfl⟩).symm

/-- Die Abbildung der Punktepaare in die Faser des Schlüssels. -/
def Pure.toFiber (a : Pure P) (x : Fin 3 × Fin 2) : {b : Pure P // b.key = a.key} :=
  ⟨a.pair x,a.pair_key x⟩

/-- Die Punktepaare beschreiben die Faser eindeutig und vollständig. -/
theorem Pure.toFiber_bij (a : Pure P) : Function.Bijective a.toFiber := by
  constructor
  · rintro ⟨i,j⟩ ⟨k,m⟩ h
    have hp := congrArg Subtype.val h
    have hl := congrArg (fun b : Pure P => b.l) hp
    have hg := congrArg (fun b : Pure P => b.g) hp
    have h1 : i = k := a.point_inj hl
    subst h1
    have h2 : i.succAbove j = i.succAbove m := a.point_inj hg
    have h3 : j = m := Fin.succAbove_right_injective h2
    rw [h3]
  · rintro ⟨b,hb⟩
    obtain ⟨hl,hg,hbb⟩ := (Pure.key_eq a b).mp hb.symm
    obtain ⟨i,hi⟩ := a.point_surj hl b.hl
    obtain ⟨k,hk⟩ := a.point_surj hg b.hg
    have hki : k ≠ i := by
      intro h
      rw [h] at hk
      exact b.ne (hi.symm.trans hk)
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hki
    refine ⟨(i,j),Subtype.ext (Pure.ext hi ?_ hbb.symm)⟩
    change a.point (i.succAbove j) = b.g
    rw [hj]
    exact hk

/-- Zu jedem reinen Schlüssel gehören genau sechs geordnete Beschreibungen. -/
theorem Pure.six (a : Pure P) : Nat.card {b : Pure P // b.key = a.key} = 6 := by
  have h := Nat.card_congr (Equiv.ofBijective a.toFiber a.toFiber_bij)
  have hc : Nat.card (Fin 3 × Fin 2) = 6 := by simp
  exact h.symm.trans hc

end Gruppen2048.Binary.Third.Plane
