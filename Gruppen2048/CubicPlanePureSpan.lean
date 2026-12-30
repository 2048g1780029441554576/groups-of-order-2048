module

public import Gruppen2048.CubicPlaneForms

/-!
# Das Erzeugnis reiner Tensoren

Für verschiedene, von null verschiedene Linearformen `l` und `g` und jede
Linearform `b ≠ 0` erzeugen die Werte von `pureTensor l g b` genau den von
`(l,0)` und `(g,0)` erzeugten Teilraum. Daraus folgt, dass `b` durch den
Tensor `pureTensor l g b` eindeutig bestimmt ist.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-! ### Die zugrunde liegende lineare Abbildung -/

/-- Die lineare Abbildung `x ↦ g x • l + l x • g`. -/
def pureSpanMap (l g : Covec d) : Vec d →ₗ[F] Covec d where
  toFun x := g x • l + l x • g
  map_add' x y := by
    change g (x + y) • l + l (x + y) • g =
      (g x • l + l x • g) + (g y • l + l y • g)
    rw [map_add g x y, map_add l x y, add_smul, add_smul]
    exact add_add_add_comm _ _ _ _
  map_smul' c x := by
    change g (c • x) • l + l (c • x) • g = c • (g x • l + l x • g)
    rw [map_smul g c x, map_smul l c x, smul_assoc c (g x) l,
      smul_assoc c (l x) g, smul_add]

/-- Auswertung der linearen Abbildung. -/
theorem pureSpanMap_apply (l g : Covec d) (x : Vec d) :
    pureSpanMap l g x = g x • l + l x • g := rfl

/-- An einer Stelle mit `g z = 1` und `l z = 0` ist der Wert gleich `l`. -/
theorem pureSpanMap_left (l g : Covec d) (z : Vec d)
    (hz1 : g z = 1) (hz0 : l z = 0) : pureSpanMap l g z = l := by
  rw [pureSpanMap_apply, hz1, hz0, one_smul, zero_smul, add_zero]

/-- An einer Stelle mit `l w = 1` und `g w = 0` ist der Wert gleich `g`. -/
theorem pureSpanMap_right (l g : Covec d) (w : Vec d)
    (hw1 : l w = 1) (hw0 : g w = 0) : pureSpanMap l g w = g := by
  rw [pureSpanMap_apply, hw1, hw0, one_smul, zero_smul, zero_add]

/-! ### Werte des reinen Tensors -/

/-- Auf der affinen Hyperebene `b = 1` stimmt der reine Tensor mit der
linearen Abbildung überein. -/
theorem pureSpan_value (l g b : Covec d) (x : Vec d) (hx : b x = 1) :
    pureTensor l g b x = ((pureSpanMap l g x, 0) : Target d) := by
  change (((g x * b x) • l + (l x * b x) • g, 0) : Target d) =
    ((g x • l + l x • g, 0) : Target d)
  rw [hx, mul_one, mul_one]

/-- Für `b x = 1` liegt der Wert der linearen Abbildung im Erzeugnis. -/
theorem pureSpan_mem_of_one (l g b : Covec d) (x : Vec d) (hx : b x = 1) :
    ((pureSpanMap l g x, 0) : Target d) ∈ tensorSpan (pureTensor l g b) := by
  have hr : ((pureSpanMap l g x, 0) : Target d) ∈
      Set.range (pureTensor l g b) := ⟨x, pureSpan_value l g b x hx⟩
  change ((pureSpanMap l g x, 0) : Target d) ∈
    Submodule.span F (Set.range (pureTensor l g b))
  exact Submodule.subset_span hr

/-- Für `b ≠ 0` liegen alle Werte der linearen Abbildung im Erzeugnis. Im Fall
`b x = 0` ist der Wert die Differenz der Werte an `x + z` und `z` mit
`b z = 1`. -/
theorem pureSpan_map_mem (l g b : Covec d) (hb : b ≠ 0) (x : Vec d) :
    ((pureSpanMap l g x, 0) : Target d) ∈ tensorSpan (pureTensor l g b) := by
  rcases scalar_cases (b x) with hx | hx
  · obtain ⟨z, hz⟩ := quadScalar_exists_one b hb
    have hxz : b (x + z) = 1 := by
      rw [map_add b x z, hx, hz, zero_add]
    have he : ((pureSpanMap l g (x + z), 0) : Target d) -
        ((pureSpanMap l g z, 0) : Target d) =
          ((pureSpanMap l g x, 0) : Target d) := by
      refine Prod.ext ?_ (sub_zero (0 : F))
      change pureSpanMap l g (x + z) - pureSpanMap l g z = pureSpanMap l g x
      rw [map_add (pureSpanMap l g) x z, add_sub_cancel_right]
    rw [← he]
    exact Submodule.sub_mem _ (pureSpan_mem_of_one l g b (x + z) hxz)
      (pureSpan_mem_of_one l g b z hz)
  · exact pureSpan_mem_of_one l g b x hx

/-- Jeder Wert des reinen Tensors liegt im Erzeugnis von `(l,0)` und
`(g,0)`. -/
theorem pureSpan_value_mem (l g b : Covec d) (x : Vec d) :
    pureTensor l g b x ∈
      Submodule.span F ({(l, 0), (g, 0)} : Set (Target d)) := by
  have he : pureTensor l g b x =
      (g x * b x) • ((l, 0) : Target d) +
        (l x * b x) • ((g, 0) : Target d) := by
    refine Prod.ext rfl ?_
    change (0 : F) = (g x * b x) * 0 + (l x * b x) * 0
    rw [mul_zero, mul_zero, add_zero]
  rw [he]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _
      (planeBasis_mem_left ((l, 0) : Target d) ((g, 0) : Target d)))
    (Submodule.smul_mem _ _
      (planeBasis_mem_right ((l, 0) : Target d) ((g, 0) : Target d)))

/-! ### Das Erzeugnis -/

/-- Das Erzeugnis eines reinen Tensors mit `b ≠ 0` ist der von `(l,0)` und
`(g,0)` erzeugte Teilraum. -/
theorem pureTensor_span (l g b : Covec d) (hl : l ≠ 0) (hg : g ≠ 0)
    (hne : l ≠ g) (hb : b ≠ 0) :
    tensorSpan (pureTensor l g b) =
      Submodule.span F ({(l, 0), (g, 0)} : Set (Target d)) := by
  apply le_antisymm
  · change Submodule.span F (Set.range (pureTensor l g b)) ≤
      Submodule.span F ({(l, 0), (g, 0)} : Set (Target d))
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    exact pureSpan_value_mem l g b x
  · -- Duale Stellen liefern die beiden Erzeuger einzeln.
    obtain ⟨z, hz1, hz0⟩ := planeBasis_separate g l hg hne.symm
    obtain ⟨w, hw1, hw0⟩ := planeBasis_separate l g hl hne
    have h1 := pureSpan_map_mem l g b hb z
    have h2 := pureSpan_map_mem l g b hb w
    rw [pureSpanMap_left l g z hz1 hz0] at h1
    rw [pureSpanMap_right l g w hw1 hw0] at h2
    exact planeBasis_span_le h1 h2

/-! ### Eindeutigkeit der dritten Linearform -/

/-- Der reine Tensor ist mit Differenzen in der dritten Linearform
verträglich. -/
theorem pureSpan_sub (l g b c : Covec d) (x : Vec d) :
    pureTensor l g (b - c) x = pureTensor l g b x - pureTensor l g c x := by
  refine Prod.ext ?_ (sub_zero (0 : F)).symm
  change (g x * (b x - c x)) • l + (l x * (b x - c x)) • g =
    ((g x * b x) • l + (l x * b x) • g) -
      ((g x * c x) • l + (l x * c x) • g)
  apply LinearMap.ext
  intro y
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,mul_sub,sub_mul]
  abel

/-- Für verschiedene, von null verschiedene `l` und `g` bestimmt der reine
Tensor die dritte Linearform eindeutig. -/
theorem pureTensor_inj (l g : Covec d) (hl : l ≠ 0) (hg : g ≠ 0)
    (hne : l ≠ g) : Function.Injective (pureTensor l g) := by
  intro b c h
  by_contra hbc
  have hd : b - c ≠ 0 := sub_ne_zero.2 hbc
  -- Der Tensor zur Differenz verschwindet überall.
  have hv : ∀ x : Vec d, pureTensor l g (b - c) x = 0 := by
    intro x
    rw [pureSpan_sub l g b c x, congrFun h x, sub_self]
  have hs : tensorSpan (pureTensor l g (b - c)) ≤ ⊥ := by
    change Submodule.span F (Set.range (pureTensor l g (b - c))) ≤ ⊥
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    exact (Submodule.mem_bot F).2 (hv x)
  -- Sein Erzeugnis enthält aber `(l,0)`, also wäre `l = 0`.
  rw [pureTensor_span l g (b - c) hl hg hne hd] at hs
  have hm : ((l, 0) : Target d) = 0 :=
    (Submodule.mem_bot F).1
      (hs (planeBasis_mem_left ((l, 0) : Target d) ((g, 0) : Target d)))
  exact hl (congrArg Prod.fst hm)

end Gruppen2048.Binary.Third
