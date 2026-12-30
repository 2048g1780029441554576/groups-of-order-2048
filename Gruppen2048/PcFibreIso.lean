module

public import Gruppen2048.PcFibre

/-!
# Rekonstruktion aus trennenden Quotienten

Sei φ eine Projektion mit Kern der Ordnung 2ᵏ. Wir wählen k Normalteiler
vom Index zwei in diesem Kern, die seine Elemente trennen. Die Quotienten
nach diesen Normalteilern bilden eine Familie über dem Bild von φ.
Die Abbildung in das Faserprodukt ist wegen der Trennung injektiv und
aufgrund der Kernordnungen auch surjektiv.
-/

@[expose] public section

namespace Gruppen2048.PC.Fibre

variable {K H : Type} [Group K] [Group H] {k : ℕ}

/-- Die von φ auf den einzelnen Quotienten induzierten Projektionen. -/
def familyProj (φ : K →* H) (N : Fin k → Subgroup K) [∀ i, (N i).Normal]
    (hNK : ∀ i, N i ≤ φ.ker) : ∀ i, (K ⧸ N i) →* H :=
  fun i => QuotientGroup.lift (N i) φ (hNK i)

section Projections

variable {φ : K →* H} {N : Fin k → Subgroup K} [∀ i, (N i).Normal]

@[simp]
theorem familyProj_mk (hNK : ∀ i, N i ≤ φ.ker) (i : Fin k) (x : K) :
    familyProj φ N hNK i (QuotientGroup.mk' (N i) x) = φ x :=
  rfl

theorem familyProj_surjective (hφ : Function.Surjective φ) (hNK : ∀ i, N i ≤ φ.ker)
    (i : Fin k) : Function.Surjective (familyProj φ N hNK i) := by
  intro y
  obtain ⟨x, rfl⟩ := hφ y
  exact ⟨QuotientGroup.mk' (N i) x, rfl⟩

private theorem card_surj {A B : Type} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) :
    Nat.card A = Nat.card B * Nat.card f.ker := by
  rw [f.ker.card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv]

/-- Da jeder Normalteiler Index zwei im Kern hat, ist auch der Kern der
entsprechenden Quotientenprojektion von Ordnung zwei. -/
theorem familyProj_ker_card [Finite K] [Finite H] (hφ : Function.Surjective φ)
    (hNK : ∀ i, N i ≤ φ.ker) (hN : ∀ i, Nat.card (N i) * 2 = Nat.card φ.ker)
    (i : Fin k) : Nat.card (familyProj φ N hNK i).ker = 2 := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := N i))
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H))
  rw [← Nat.mul_assoc, ← card_surj _ (familyProj_surjective hφ hNK i),
    ← (N i).card_eq_card_quotient_mul_card_subgroup,
    Nat.mul_comm 2 (Nat.card (N i)), hN i, card_surj φ hφ]

end Projections

/-- Sind die Quotienten gemeinsam auf dem Kern treu, so ergibt die
kanonische Abbildung einen Isomorphismus über H. -/
theorem family_iso [Finite K] [Finite H] (φ : K →* H) (hφ : Function.Surjective φ)
    (hk : Nat.card φ.ker = 2 ^ k) (N : Fin k → Subgroup K) [∀ i, (N i).Normal]
    (hNK : ∀ i, N i ≤ φ.ker) (hN : ∀ i, Nat.card (N i) * 2 = Nat.card φ.ker)
    (hsep : ∀ x ∈ φ.ker, (∀ i, x ∈ N i) → x = 1) :
    ∃ e : K ≃* bundle (familyProj φ N hNK), ∀ x, base _ (e x) = φ x := by
  let π := familyProj φ N hNK
  let q := fun i => QuotientGroup.mk' (N i)
  have hq : ∀ i x, π i (q i x) = φ x := fun i x => familyProj_mk hNK i x
  let f := lift π φ q hq
  have hinj : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    refine eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr ?_
    obtain ⟨h₀, hi⟩ := (mem_ker_lift hq x).mp hx
    exact hsep x (MonoidHom.mem_ker.mpr h₀) fun i =>
      (QuotientGroup.eq_one_iff x).mp (hi i)
  have hπ : ∀ i, Function.Surjective (π i) := familyProj_surjective hφ hNK
  have hker : Nat.card (base π).ker = 2 ^ k := by
    rw [ker_card (familyProj_ker_card hφ hNK hN), Fintype.card_fin]
  have hc : Nat.card K = Nat.card (bundle π) := by
    rw [card_surj φ hφ, card_surj (base π) (base_surjective hπ), hk, hker]
  have hbij := (Nat.bijective_iff_injective_and_card f).mpr ⟨hinj,hc⟩
  exact ⟨MulEquiv.ofBijective f hbij, fun _ => rfl⟩

end Gruppen2048.PC.Fibre
