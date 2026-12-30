module

public import Gruppen2048.PcSpaceFreeTwo
public import Gruppen2048.PcSpaceSystems4

/-!
# Freie Quadrupel zu zwei Vertauschungsblöcken

Gezählt werden die Quadrupel `(x, y, z, w)`, bei denen der Basiswechsel `g`
sowohl `x` und `y` als auch `z` und `w` vertauscht und für die weder `x + y`
noch `z + w` noch deren Summe im verbotenen Raum `K` liegt.

Wegen `y = g x` und `w = g z` ist ein solches Quadrupel durch das Paar `(x, z)`
von Fixvektoren von `g ^ 2` bestimmt. Zu festem `x` sind für `z` zwei disjunkte
Mengen verboten, die durch die Verschiebung um `x` aufeinander abgebildet werden.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ} (K : Plane d) (g : BasisChange d)

/-! ## Reduktion auf Paare -/

/-- Einsetzen von `y = g x` und `w = g z` in die Bedingungen. -/
private theorem freeDouble_forward {x y z w : Vec d}
    (h : (x + y ∉ K ∧ z + w ∉ K ∧ x + y + (z + w) ∉ K) ∧
      g x = y ∧ g y = x ∧ g z = w ∧ g w = z) :
    (x + g x ∉ K ∧ z + g z ∉ K ∧ x + g x + (z + g z) ∉ K) ∧
      g (g x) = x ∧ g (g z) = z := by
  obtain ⟨hK, hx, hy, hz, hw⟩ := h
  subst hx
  subst hz
  exact ⟨hK, hy, hw⟩

/-- Die freien Quadrupel entsprechen Paaren von Fixvektoren von `g ^ 2`. -/
private theorem freeDouble_quads_eq_pairs :
    quads (fun x y z w => (x + y ∉ K ∧ z + w ∉ K ∧ x + y + (z + w) ∉ K) ∧
        g x = y ∧ g y = x ∧ g z = w ∧ g w = z) =
      pairs (fun x z => (x + g x ∉ K ∧ z + g z ∉ K ∧ x + g x + (z + g z) ∉ K) ∧
        g (g x) = x ∧ g (g z) = z) := by
  let e : {u : Vec d × Vec d × Vec d × Vec d //
        (u.1 + u.2.1 ∉ K ∧ u.2.2.1 + u.2.2.2 ∉ K ∧
          u.1 + u.2.1 + (u.2.2.1 + u.2.2.2) ∉ K) ∧
        g u.1 = u.2.1 ∧ g u.2.1 = u.1 ∧ g u.2.2.1 = u.2.2.2 ∧
          g u.2.2.2 = u.2.2.1} ≃
      {v : Vec d × Vec d //
        (v.1 + g v.1 ∉ K ∧ v.2 + g v.2 ∉ K ∧
          v.1 + g v.1 + (v.2 + g v.2) ∉ K) ∧
        g (g v.1) = v.1 ∧ g (g v.2) = v.2} :=
    { toFun := fun u => ⟨(u.1.1, u.1.2.2.1),
        freeDouble_forward K g (x := u.1.1) (y := u.1.2.1)
          (z := u.1.2.2.1) (w := u.1.2.2.2) u.2⟩
      invFun := fun v => ⟨(v.1.1, g v.1.1, v.1.2, g v.1.2),
        v.2.1, rfl, v.2.2.1, rfl, v.2.2.2⟩
      left_inv := fun u => Subtype.ext
        (Prod.ext rfl (Prod.ext u.2.2.1 (Prod.ext rfl u.2.2.2.2.1)))
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-! ## Die Faser über einem festen Vektor -/

/-- Die Verschiebung um einen Fixvektor `x` von `g ^ 2` bildet die beiden
verbotenen Mengen bijektiv aufeinander ab. -/
private theorem freeDouble_translate {x : Vec d} (hg : g (g x) = x) :
    singles (fun z => g (g z) = z ∧ x + g x + (z + g z) ∈ K) =
      singles (fun z => g (g z) = z ∧ z + g z ∈ K) := by
  have hadd : ∀ a b : Vec d, g (a + b) = g a + g b := fun a b => map_add g a b
  unfold singles
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.addLeft x) ?_)
  intro z
  change (g (g z) = z ∧ x + g x + (z + g z) ∈ K) ↔
    (g (g (x + z)) = x + z ∧ x + z + g (x + z) ∈ K)
  -- Die Abbildung `g ^ 2` verschiebt sich um `x`.
  have h₁ : g (g (x + z)) = x + g (g z) := by
    rw [hadd x z, hadd (g x) (g z), hg]
  -- Die Abbildung `v ↦ v + g v` ist additiv.
  have h₂ : x + z + g (x + z) = x + g x + (z + g z) := by
    rw [hadd x z]
    exact add_add_add_comm x z (g x) (g z)
  constructor
  · rintro ⟨hz, hk⟩
    refine ⟨?_, ?_⟩
    · rw [h₁, hz]
    · rw [h₂]
      exact hk
  · rintro ⟨hz, hk⟩
    rw [h₁] at hz
    rw [h₂] at hk
    exact ⟨add_left_cancel hz, hk⟩

/-- Zu einem Fixvektor `x` von `g ^ 2` mit `x + g x` außerhalb von `K` zerfallen
die Fixvektoren von `g ^ 2` in die zulässigen und in zwei gleich große
verbotene Mengen. -/
private theorem freeDouble_fiber_card {x : Vec d}
    (hg : g (g x) = x) (hx : x + g x ∉ K) :
    singles (fun z => g (g z) = z ∧ z + g z ∉ K ∧ x + g x + (z + g z) ∉ K) +
        2 * singles (fun z => g (g z) = z ∧ z + g z ∈ K) =
      singles (fun z => g (g z) = z) := by
  -- Zuerst wird danach zerlegt, ob `z + g z` in `K` liegt.
  have h₁ : singles (fun z => g (g z) = z) =
      singles (fun z => g (g z) = z ∧ z + g z ∈ K) +
        singles (fun z => g (g z) = z ∧ z + g z ∉ K) :=
    freePair_singles_split (fun z => g (g z) = z) (fun z => z + g z ∈ K)
  -- Der Rest wird nach der zweiten verbotenen Bedingung zerlegt.
  have h₂ : singles (fun z => g (g z) = z ∧ z + g z ∉ K) =
      singles (fun z => (g (g z) = z ∧ z + g z ∉ K) ∧ x + g x + (z + g z) ∈ K) +
        singles (fun z => (g (g z) = z ∧ z + g z ∉ K) ∧
          x + g x + (z + g z) ∉ K) :=
    freePair_singles_split (fun z => g (g z) = z ∧ z + g z ∉ K)
      (fun z => x + g x + (z + g z) ∈ K)
  -- Die beiden verbotenen Mengen sind disjunkt.
  have hdisj : ∀ z : Vec d, x + g x + (z + g z) ∈ K → z + g z ∉ K := by
    intro z hxz hz
    have h := K.sub_mem hxz hz
    rw [add_sub_cancel_right] at h
    exact hx h
  have h₃ : singles (fun z => (g (g z) = z ∧ z + g z ∉ K) ∧
        x + g x + (z + g z) ∈ K) =
      singles (fun z => g (g z) = z ∧ x + g x + (z + g z) ∈ K) :=
    freePair_singles_congr (fun z =>
      ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hdisj z h.2⟩, h.2⟩⟩)
  have h₄ : singles (fun z => (g (g z) = z ∧ z + g z ∉ K) ∧
        x + g x + (z + g z) ∉ K) =
      singles (fun z => g (g z) = z ∧ z + g z ∉ K ∧ x + g x + (z + g z) ∉ K) :=
    freePair_singles_congr (fun z =>
      ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩)
  have h₅ := freeDouble_translate K g hg
  omega

/-! ## Die Zahl der freien Quadrupel -/

/-- Zahl der Quadrupel aus zwei vertauschten Paaren, deren Paarsummen modulo `K`
linear unabhängig sind. -/
theorem free_quads_double :
    quads (fun x y z w => (x + y ∉ K ∧ z + w ∉ K ∧ x + y + (z + w) ∉ K) ∧
        g x = y ∧ g y = x ∧ g z = w ∧ g w = z) =
      let a := solutions g [true,false]
      let b := singles (fun x => g (g x) = x ∧ x + g x ∈ K)
      (a-b) * (a-2*b) := by
  have hmain : pairs (fun x z =>
        (x + g x ∉ K ∧ z + g z ∉ K ∧ x + g x + (z + g z) ∉ K) ∧
          g (g x) = x ∧ g (g z) = z) =
      singles (fun x => g (g x) = x ∧ x + g x ∉ K) *
        (singles (fun x => g (g x) = x) -
          2 * singles (fun x => g (g x) = x ∧ x + g x ∈ K)) := by
    refine freePair_pairs_of_const _ _ _ ?_ ?_
    · intro x hx
      have hf := freeDouble_fiber_card K g hx.1 hx.2
      have he : singles (fun z =>
            (x + g x ∉ K ∧ z + g z ∉ K ∧ x + g x + (z + g z) ∉ K) ∧
              g (g x) = x ∧ g (g z) = z) =
          singles (fun z => g (g z) = z ∧ z + g z ∉ K ∧
            x + g x + (z + g z) ∉ K) :=
        freePair_singles_congr (fun z =>
          ⟨fun h => ⟨h.2.2, h.1.2.1, h.1.2.2⟩,
            fun h => ⟨⟨hx.2, h.2.1, h.2.2⟩, hx.1, h.1⟩⟩)
      have hc : singles (fun z => g (g z) = z ∧ z + g z ∉ K ∧
            x + g x + (z + g z) ∉ K) =
          singles (fun x => g (g x) = x) -
            2 * singles (fun x => g (g x) = x ∧ x + g x ∈ K) := by
        omega
      exact he.trans hc
    · intro x hx z h
      exact hx ⟨h.2.1, h.1.1⟩
  -- Die zulässigen ersten Vektoren bilden das Komplement der verbotenen.
  have hs : singles (fun x => g (g x) = x) =
      singles (fun x => g (g x) = x ∧ x + g x ∈ K) +
        singles (fun x => g (g x) = x ∧ x + g x ∉ K) :=
    freePair_singles_split (fun x => g (g x) = x) (fun x => x + g x ∈ K)
  have hd : singles (fun x => g (g x) = x ∧ x + g x ∉ K) =
      singles (fun x => g (g x) = x) -
        singles (fun x => g (g x) = x ∧ x + g x ∈ K) := by
    omega
  -- Die Fixvektoren von `g ^ 2` werden durch `solutions` gezählt.
  rw [hd, freeSwap_singles g] at hmain
  exact (freeDouble_quads_eq_pairs K g).trans hmain

end Gruppen2048.Binary.Space
