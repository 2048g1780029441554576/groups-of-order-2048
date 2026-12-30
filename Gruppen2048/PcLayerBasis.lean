module

public import Gruppen2048.Extremes

/-!
# Koordinatenkerne einer zentralen elementarabelschen Schicht

Nach Wahl eines Isomorphismus mit dem Produkt von k Gruppen der Ordnung
zwei werden die Kerne der Koordinatenabbildungen in die umgebende Gruppe
eingebettet. Sie sind dort normal und trennen jedes nichttriviale Element der Schicht
von der Eins. Die umgebende Gruppe selbst darf unendlich sein.
-/

@[expose] public section

namespace Gruppen2048.PC

theorem layer_basis {G : Type} [Group G] {K : Subgroup G} {k : ℕ}
    (hk : Nat.card K = 2^k) (hz : ∀ x ∈ K, x^2 = 1 ∧ x ∈ Subgroup.center G) :
    ∃ N : Fin k → Subgroup G, (∀ i, (N i).Normal) ∧ (∀ i, N i ≤ K) ∧
      (∀ i, Nat.card (N i) * 2 = Nat.card K) ∧
      ∀ x ∈ K, (∀ i, x ∈ N i) → x = 1 := by
  have : Finite K := Nat.finite_of_card_ne_zero (hk.symm ▸ (Nat.two_pow_pos k).ne')
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    change Nat.card (ZMod 2) = 2
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hc : Nat.card K = Nat.card (Fin k → Multiplicative (ZMod 2)) := by
    rw [Nat.card_fun, Nat.card_fin, h2, hk]
  have hs : ∀ x : K, x^2 = 1 := fun x => Subtype.ext (hz x x.property).1
  have hs' : ∀ x : Fin k → Multiplicative (ZMod 2), x^2 = 1 := by
    intro x
    funext i
    rw [Pi.pow_apply]
    apply Multiplicative.toAdd.injective
    change (2 : ℕ) • (x i).toAdd = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨e⟩ := elementary_iso hc hs hs'
  let π (i : Fin k) : K →* Multiplicative (ZMod 2) :=
    (Pi.evalMonoidHom (fun _ : Fin k => Multiplicative (ZMod 2)) i).comp e.toMonoidHom
  have hπ (i : Fin k) : Function.Surjective (π i) := by
    intro y
    obtain ⟨x,hx⟩ := e.surjective (fun _ => y)
    exact ⟨x, congrFun hx i⟩
  let N (i : Fin k) : Subgroup G := (π i).ker.map K.subtype
  have hle (i : Fin k) : N i ≤ K := Subgroup.map_subtype_le _
  refine ⟨N, fun i => Subgroup.normal_of_le_center (fun x hx => (hz x (hle i hx)).2),
    hle, ?_, ?_⟩
  · intro i
    have hq : Nat.card (K ⧸ (π i).ker) = 2 :=
      (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (π i) (hπ i)).toEquiv).trans h2
    change Nat.card ((π i).ker.map K.subtype) * 2 = Nat.card K
    rw [Subgroup.card_map_of_injective K.subtype_injective, Nat.mul_comm]
    have hcard := (π i).ker.card_eq_card_quotient_mul_card_subgroup
    rw [hq] at hcard
    exact hcard.symm
  · intro x hx hm
    have hx1 : e ⟨x,hx⟩ = 1 := by
      funext i
      obtain ⟨y,hy,he⟩ := Subgroup.mem_map.mp (hm i)
      have he' : y = ⟨x,hx⟩ := Subtype.ext he
      subst y
      exact MonoidHom.mem_ker.mp hy
    exact congrArg Subtype.val ((map_eq_one_iff e e.injective).mp hx1)

end Gruppen2048.PC
