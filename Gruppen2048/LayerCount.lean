module

public import Gruppen2048.LayerAction

/-! Die Profilzahl als Summe der Stabilisator-Mittelwerte. Das Modell
lässt die vier Schichtdimensionen frei und zählt auch leere Fasern korrekt. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {d e h k : ℕ}

theorem fibre_card (a : Frame d e h k) :
    Nat.card {t : Fourth.Label.Types d e h k // project t = key a} = Nat.card (Orbits a) := by
  let W := {t : Fourth.Label.Types d e h k // project t = key a}
  let j (p : Raw a) : W := ⟨Quotient.mk _ p.val,congrArg key p.property⟩
  have hj : Function.Surjective j := by
    rintro ⟨t,ht⟩
    obtain ⟨p,hp⟩ := choose_in_class a t ht
    exact ⟨p,Subtype.ext hp⟩
  have he (p q : Raw a) : j p = j q ↔ orbit p = orbit q := by
    rw [orbit_eq,Fourth.Label.iso_iff,Subtype.ext_iff]
    exact Quotient.eq
  choose r hr using orbit_onto a
  let f : Orbits a → W := fun x => j (r x)
  have hi : Function.Injective f := by
    intro x y hxy
    have hh := (he (r x) (r y)).mp hxy
    rwa [hr,hr] at hh
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨p,rfl⟩ := hj x
    exact ⟨orbit p,(he _ _).mpr (hr _)⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

noncomputable def mass (a : Frame d e h k) : ℕ :=
  let := Fintype.ofFinite (stab a)
  ∑ g : stab a, Nat.card (MulAction.fixedBy (Fibre a) g)

theorem burnside (a : Frame d e h k) :
    mass a = Nat.card (Orbits a) * Nat.card (stab a) := by
  classical
  let := Fintype.ofFinite (stab a)
  let := Fintype.ofFinite (Fibre a)
  let := Fintype.ofFinite (Orbits a)
  unfold mass
  simp only [Nat.card_eq_fintype_card]
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (stab a) (Fibre a)

theorem orbit_card (a : Frame d e h k) :
    Nat.card (Orbits a) = mass a / Nat.card (stab a) := by
  rw [burnside,Nat.mul_div_cancel _ (Nat.card_pos (α := stab a))]

theorem profile_sum (hs : d+e+h+k = 11) (hd : 0 < d) (he : 0 < e) (hh : 0 < h) (hk : 0 < k)
    {I : Type} [Fintype I] (r : I → Frame d e h k)
    (hr : Function.Bijective (fun i => key (r i))) :
    profileCount [d,e,h,k] = ∑ i, mass (r i) / Nat.card (stab (r i)) := by
  rw [profile_four hs hd he hh hk]
  exact card_total_reps project (fun i => key (r i)) hr _
    (fun i => (fibre_card (r i)).trans (orbit_card _))

noncomputable def orbitSum (d e h k : ℕ) : ℕ :=
  let := Fintype.ofFinite (Bases d e h k)
  ∑ i : Bases d e h k, mass i.out / Nat.card (stab i.out)

theorem profile_orbit_sum (hs : d+e+h+k = 11) (hd : 0 < d) (he : 0 < e) (hh : 0 < h)
    (hk : 0 < k) : profileCount [d,e,h,k] = orbitSum d e h k := by
  let := Fintype.ofFinite (Bases d e h k)
  apply profile_sum hs hd he hh hk (fun i : Bases d e h k => i.out)
  have hx : (fun i : Bases d e h k => key i.out) = id := funext Quotient.out_eq
  rw [hx]
  exact Function.bijective_id

theorem profile_5222 : profileCount [5,2,2,2] = orbitSum 5 2 2 2 :=
  profile_orbit_sum (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms unused
#print axioms lower_unique
#print axioms upper_unique
#print axioms step_iff_cochain
#print axioms orbit_eq
#print axioms profile_sum
#print axioms profile_orbit_sum
#print axioms profile_5222

end Gruppen2048.Binary.Fourth.Layer
