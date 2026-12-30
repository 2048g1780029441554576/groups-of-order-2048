module

public import Gruppen2048.CubicRawSpan

/-! Der Spielraum `slack` zweier aufgespannter Untermodule wird durch
Anheftungen `pin` und Spalteneinträge `injectSlot` der Erzeuger aufgespannt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k m : ℕ}

noncomputable def firstBlockLinear (k : ℕ) (V : Type) [AddCommGroup V] [Module F V] :
    (Vec k →ₗ[F] V) →ₗ[F] Blocks k V where
  toFun X := (X, 0, 0)
  map_add' X Y := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change (0 : Vec 0 →ₗ[F] V) = 0 + 0
      exact (add_zero _).symm
    · change (0 : V) = 0 + 0
      exact (add_zero _).symm
  map_smul' c X := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change (0 : Vec 0 →ₗ[F] V) = c • (0 : Vec 0 →ₗ[F] V)
      exact (smul_zero c).symm
    · change (0 : V) = c • (0 : V)
      exact (smul_zero c).symm

/-- `pin` als lineare Abbildung. -/
noncomputable def pinLinear (k : ℕ) (V : Type) [AddCommGroup V] [Module F V] :
    V →ₗ[F] Blocks k V where
  toFun v := pin k v
  map_add' v w := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change (0 : Vec k →ₗ[F] V) = 0 + 0
      exact (add_zero _).symm
    · change (0 : Vec 0 →ₗ[F] V) = 0 + 0
      exact (add_zero _).symm
  map_smul' c v := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change (0 : Vec k →ₗ[F] V) = c • (0 : Vec k →ₗ[F] V)
      exact (smul_zero c).symm
    · change (0 : Vec 0 →ₗ[F] V) = c • (0 : Vec 0 →ₗ[F] V)
      exact (smul_zero c).symm

/-- `injectSlot i` als lineare Abbildung. -/
noncomputable def injectSlotLinear (i : Fin k) : V →ₗ[F] Blocks k V :=
  (firstBlockLinear k V).comp (spokeLinear i)

theorem pinLinear_apply (k : ℕ) (v : V) : pinLinear k V v = pin k v := rfl

theorem injectSlotLinear_apply (i : Fin k) (v : V) :
    injectSlotLinear i v = injectSlot i v := rfl

/-- Alle Blöcke außer dem mittleren werden in Spalten zerlegt. Der mittlere ist null. -/
theorem sum_injectSlot_add_pin (D : Blocks k V) :
    (∑ i : Fin k, injectSlot i (D.1 (unit i))) + pin k D.2.2 = D := by
  have h1 : ∑ i : Fin k, injectSlot i (D.1 (unit i)) = firstBlockLinear k V D.1 := by
    calc
      ∑ i : Fin k, injectSlot i (D.1 (unit i)) =
          ∑ i : Fin k, firstBlockLinear k V (spoke i (D.1 (unit i))) :=
        Finset.sum_congr rfl fun i _ => rfl
      _ = firstBlockLinear k V (∑ i : Fin k, spoke i (D.1 (unit i))) :=
        (map_sum (firstBlockLinear k V) _ _).symm
      _ = firstBlockLinear k V D.1 := by rw [sum_spoke_unit D.1]
  rw [h1]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change D.1 + 0 = D.1
    exact add_zero D.1
  · refine LinearMap.ext fun x => ?_
    have hx : x = 0 := funext fun i => Fin.elim0 i
    rw [hx, LinearMap.map_zero, LinearMap.map_zero]
  · change 0 + D.2.2 = D.2.2
    exact zero_add D.2.2

/-- Punktweise Beschreibung des Spielraums. -/
theorem mem_slack_iff_values (I N : Submodule F V) (k r : ℕ)
    (D : (Vec k →ₗ[F] V) × (Vec r →ₗ[F] V) × V) :
    D ∈ slack I N k r ↔
      (∀ x, D.1 x ∈ I) ∧ (∀ y, D.2.1 y ∈ I) ∧ D.2.2 ∈ N := by
  rw [slack, Submodule.mem_prod, Submodule.mem_prod,
    mem_component_iff_forall, mem_component_iff_forall]

/-- Liegen die Bilder aller Erzeuger in `T`, so liegt das Bild des ganzen
Aufspanns in `T`. -/
theorem map_mem_of_mem_span {E : Type} [AddCommGroup E] [Module F E]
    (L : V →ₗ[F] E) {S : Set V} (T : Submodule F E) (hS : ∀ u ∈ S, L u ∈ T)
    {v : V} (hv : v ∈ Submodule.span F S) : L v ∈ T := by
  induction hv using Submodule.span_induction with
  | mem u hu => exact hS u hu
  | zero =>
    rw [map_zero]
    exact T.zero_mem
  | add a b _ _ ha hb =>
    rw [map_add]
    exact T.add_mem ha hb
  | smul c a _ ha =>
    rw [map_smul]
    exact T.smul_mem c ha

/-- Der Spielraum aufgespannter Untermodule wird von den Anheftungen der
Erzeuger aus `W` und den Spalteneinträgen der Erzeuger aus `U` aufgespannt. -/
theorem slack_span (k : ℕ) (U W : Set V) :
    slack (Submodule.span F U) (Submodule.span F W) k 0 =
      Submodule.span F ((pin k '' W) ∪
        {D : Blocks k V | ∃ (i : Fin k) (v : V), v ∈ U ∧ injectSlot i v = D}) := by
  apply le_antisymm
  · intro D hD
    obtain ⟨hU, _, hW⟩ := (mem_slack_iff_values _ _ k 0 D).mp hD
    -- Die Anheftung kommt aus dem Aufspann von `W`.
    have hpin : pin k D.2.2 ∈ Submodule.span F ((pin k '' W) ∪
        {D : Blocks k V | ∃ (i : Fin k) (v : V), v ∈ U ∧ injectSlot i v = D}) := by
      rw [← pinLinear_apply]
      refine map_mem_of_mem_span (pinLinear k V) _ (fun w hw => ?_) hW
      exact Submodule.subset_span (Or.inl ⟨w, hw, rfl⟩)
    -- Jeder Spalteneintrag kommt aus dem Aufspann von `U`.
    have hslot : ∀ i : Fin k, injectSlot i (D.1 (unit i)) ∈
        Submodule.span F ((pin k '' W) ∪
          {D : Blocks k V | ∃ (i : Fin k) (v : V), v ∈ U ∧ injectSlot i v = D}) := by
      intro i
      rw [← injectSlotLinear_apply]
      refine map_mem_of_mem_span (injectSlotLinear i) _ (fun u hu => ?_) (hU (unit i))
      exact Submodule.subset_span (Or.inr ⟨i, u, hu, rfl⟩)
    have hsum := Submodule.add_mem _
      (Submodule.sum_mem _ fun (i : Fin k) (_ : i ∈ Finset.univ) => hslot i) hpin
    rw [sum_injectSlot_add_pin D] at hsum
    exact hsum
  · refine Submodule.span_le.mpr ?_
    rintro D (⟨w, hw, rfl⟩ | ⟨i, v, hv, rfl⟩)
    · refine (mem_slack_iff_values _ _ k 0 (pin k w)).mpr ⟨fun x => ?_, fun y => ?_, ?_⟩
      · change (0 : V) ∈ Submodule.span F U
        exact Submodule.zero_mem _
      · change (0 : V) ∈ Submodule.span F U
        exact Submodule.zero_mem _
      · change w ∈ Submodule.span F W
        exact Submodule.subset_span hw
    · refine (mem_slack_iff_values _ _ k 0 (injectSlot i v)).mpr
        ⟨fun x => ?_, fun y => ?_, ?_⟩
      · change x i • v ∈ Submodule.span F U
        exact Submodule.smul_mem _ (x i) (Submodule.subset_span hv)
      · change (0 : V) ∈ Submodule.span F U
        exact Submodule.zero_mem _
      · change (0 : V) ∈ Submodule.span F W
        exact Submodule.zero_mem _

end Gruppen2048.Binary.Third.Pairing
