module

public import Gruppen2048.CubicYSum

/-! Der Trägerraum eines Datums mit eindimensionaler letzter Schicht ist
nicht null und niemals in einer flachen Geraden `⟨(l,0)⟩` enthalten. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

/-- Ein Skalar über dem Körper mit zwei Elementen ist null oder eins. -/
theorem supportNonzero_cases (t : F) : t = 0 ∨ t = 1 := by
  have key : ∀ u : F, u = 0 ∨ u = 1 := by decide
  exact key t

/-- Jeder Vektor hebt sich bei Verdopplung weg. -/
theorem supportNonzero_double {k : ℕ} (v : Vec k) : v + v = 0 := by
  have key : ∀ u : F, u + u = 0 := by decide
  funext i
  exact key (v i)

/-- Ein von null verschiedener Vektor der Länge eins ist der einzige solche. -/
theorem supportNonzero_vec_one (z v : Vec 1) (hz : z ≠ 0) : v = 0 ∨ v = z := by
  rcases supportNonzero_cases (toField v) with hv | hv
  · exact Or.inl (toField_inj (hv.trans (map_zero toField).symm))
  · rcases supportNonzero_cases (toField z) with h | h
    · exact absurd (toField_inj (h.trans (map_zero toField).symm)) hz
    · exact Or.inr (toField_inj (hv.trans h.symm))

/-- Der Träger verschwindet genau dann, wenn Quadrate und Wirkung verschwinden. -/
theorem supportMap_range_eq_bot (S : Vec e →ₗ[F] Vec 1) (B : ActionData d e 1) :
    LinearMap.range (supportMap S B) = ⊥ ↔
      (∀ w, S w = 0) ∧ ∀ x w, B x w = 0 := by
  constructor
  · intro hr
    have hz : supportMap S B = 0 := LinearMap.range_eq_bot.mp hr
    refine ⟨fun w => ?_, fun x w => ?_⟩
    · have h : toField (S w) = 0 :=
        congrArg (fun f : Vec e →ₗ[F] (Covec d × F) => (f w).2) hz
      exact toField_inj (h.trans (map_zero toField).symm)
    · have h : toField (B x w) = 0 :=
        congrArg (fun f : Vec e →ₗ[F] (Covec d × F) => (f w).1 x) hz
      exact toField_inj (h.trans (map_zero toField).symm)
  · rintro ⟨hS, hB⟩
    refine LinearMap.range_eq_bot.mpr
      (LinearMap.ext fun w => Prod.ext (LinearMap.ext fun x => ?_) ?_)
    · change toField (B x w) = 0
      rw [hB x w, map_zero]
    · change toField (S w) = 0
      rw [hS w, map_zero]

/-- Die letzte Schicht wird genau dann erzeugt, wenn der Träger nicht null ist. -/
theorem full_iff_support (S : Vec e →ₗ[F] Vec 1) (B : ActionData d e 1) :
    Full S B ↔ LinearMap.range (supportMap S B) ≠ ⊥ := by
  constructor
  · intro hf hr
    obtain ⟨hS, hB⟩ := (supportMap_range_eq_bot S B).mp hr
    have hf' : AddSubgroup.closure
        (Set.range S ∪ {z | ∃ x w, B x w = z} : Set (Vec 1)) = ⊤ := hf
    have hle : AddSubgroup.closure
        (Set.range S ∪ {z | ∃ x w, B x w = z} : Set (Vec 1)) ≤ ⊥ := by
      rw [AddSubgroup.closure_le]
      rintro z (⟨w, hw⟩ | ⟨x, w, hw⟩)
      · have hz : z ∈ (⊥ : AddSubgroup (Vec 1)) :=
          AddSubgroup.mem_bot.mpr (hw.symm.trans (hS w))
        exact hz
      · have hz : z ∈ (⊥ : AddSubgroup (Vec 1)) :=
          AddSubgroup.mem_bot.mpr (hw.symm.trans (hB x w))
        exact hz
    rw [hf'] at hle
    -- Der Einsvektor läge sonst in der trivialen Untergruppe.
    have hone : (fun _ => 1 : Vec 1) ∈ (⊥ : AddSubgroup (Vec 1)) :=
      hle (AddSubgroup.mem_top _)
    have hzero : (fun _ => 1 : Vec 1) = 0 := AddSubgroup.mem_bot.mp hone
    have hbit : (1 : F) = 0 := congrFun hzero 0
    have hne : (1 : F) ≠ 0 := by decide
    exact hne hbit
  · intro hr
    have hex : ∃ z ∈ (Set.range S ∪ {z | ∃ x w, B x w = z} : Set (Vec 1)),
        z ≠ 0 := by
      refine Classical.byContradiction fun hno => hr ?_
      refine (supportMap_range_eq_bot S B).mpr ⟨fun w => ?_, fun x w => ?_⟩
      · exact Classical.byContradiction fun hne =>
          hno ⟨S w, Or.inl ⟨w, rfl⟩, hne⟩
      · exact Classical.byContradiction fun hne =>
          hno ⟨B x w, Or.inr ⟨x, w, rfl⟩, hne⟩
    obtain ⟨z, hz, hne⟩ := hex
    change AddSubgroup.closure
        (Set.range S ∪ {z | ∃ x w, B x w = z} : Set (Vec 1)) = ⊤
    rw [eq_top_iff]
    intro v _
    rcases supportNonzero_vec_one z v hne with h | h
    · rw [h]
      exact AddSubgroup.zero_mem _
    · rw [h]
      exact AddSubgroup.subset_closure hz

/-- Der Trägerraum eines Datums ist nicht null. -/
theorem Datum.support_nonzero (A : Datum d e 1) : A.supportSpace ≠ ⊥ :=
  (full_iff_support A.S A.B).mp A.full

/-- Der Trägerraum liegt niemals in der von `(l,0)` erzeugten Geraden. -/
theorem Datum.not_flat_line (A : Datum d e 1) (l : Covec d) :
    ¬ A.supportSpace ≤ Submodule.span F {(l,(0:F))} := by
  intro hL
  have hmem : ∀ w, ∃ t : F, t • (l,(0:F)) = supportMap A.S A.B w := by
    intro w
    have hw : supportMap A.S A.B w ∈ A.supportSpace :=
      LinearMap.mem_range.mpr ⟨w, rfl⟩
    exact Submodule.mem_span_singleton.mp (hL hw)
  -- Die Quadrate der mittleren Schicht verschwinden.
  have hS : ∀ w, A.S w = 0 := by
    intro w
    obtain ⟨t, ht⟩ := hmem w
    have h : t * 0 = toField (A.S w) := congrArg Prod.snd ht
    rw [mul_zero] at h
    exact toField_inj (h.symm.trans (map_zero toField).symm)
  -- Die Wirkung hängt nur über `l` vom ersten Argument ab.
  have hB : ∀ w, ∃ t : F, ∀ x, toField (A.B x w) = t * l x := by
    intro w
    obtain ⟨t, ht⟩ := hmem w
    refine ⟨t, fun x => ?_⟩
    have h : t * l x = toField (A.B x w) :=
      congrArg (fun p : Covec d × F => p.1 x) ht
    exact h.symm
  have hBzero : ∀ x w, A.B x w = 0 := by
    by_cases hex : ∃ a, l a = 1
    · obtain ⟨a, ha⟩ := hex
      have hsc : ∀ x w, A.B x w = l x • A.B a w := by
        intro x w
        obtain ⟨t, ht⟩ := hB w
        have h1 : toField (A.B a w) = t := by
          rw [ht a, ha, mul_one]
        have h2 : toField (l x • A.B a w) = l x * t := by
          rw [map_smul, smul_eq_mul, h1]
        exact toField_inj ((ht x).trans ((mul_comm t (l x)).trans h2.symm))
      -- Auf allen Quadraten verschwindet die Wirkung von `a`.
      have hq : ∀ x, A.B a (quad A.s x) = 0 := by
        intro x
        rcases supportNonzero_cases (l x) with hx | hx
        · have h : A.S (cross A.s x a + cross A.s a x) +
              (A.B x (cross A.s x a + cross A.s a x) +
                A.B a (quad A.s x)) = 0 := A.ok x a
          have hBx : A.B x (cross A.s x a + cross A.s a x) = 0 := by
            rw [hsc x, hx, zero_smul]
          rw [hS, hBx, zero_add, zero_add] at h
          exact h
        · have h : A.S (cross A.s x x + cross A.s x x) +
              (A.B x (cross A.s x x + cross A.s x x) +
                A.B x (quad A.s x)) = 0 := A.ok x x
          have hBx : A.B x (cross A.s x x + cross A.s x x) = 0 := by
            rw [supportNonzero_double (cross A.s x x), map_zero (A.B x)]
          rw [hS, hBx, zero_add, zero_add] at h
          have h1 : A.B x (quad A.s x) = A.B a (quad A.s x) := by
            rw [hsc x, hx, one_smul]
          exact h1.symm.trans h
      -- Die Quadrate erzeugen die mittlere Schicht.
      have hT : ∀ w, A.B a w = 0 := by
        intro w
        have hw : w ∈ AddSubgroup.closure (Set.range (quad A.s)) := by
          rw [quad_span A.s]
          exact AddSubgroup.mem_top w
        have hle : AddSubgroup.closure (Set.range (quad A.s)) ≤
            (LinearMap.ker (A.B a)).toAddSubgroup := by
          rw [AddSubgroup.closure_le]
          rintro _ ⟨x, rfl⟩
          have hk : quad A.s x ∈ LinearMap.ker (A.B a) :=
            LinearMap.mem_ker.mpr (hq x)
          exact hk
        have hk : w ∈ LinearMap.ker (A.B a) := hle hw
        exact LinearMap.mem_ker.mp hk
      intro x w
      rw [hsc x w, hT w, smul_zero]
    · intro x w
      -- Ohne ein solches `a` ist `l` die Nullform.
      have hx : l x = 0 := by
        rcases supportNonzero_cases (l x) with h | h
        · exact h
        · exact absurd ⟨x, h⟩ hex
      obtain ⟨t, ht⟩ := hB w
      have h : toField (A.B x w) = 0 := by
        rw [ht x, hx, mul_zero]
      exact toField_inj (h.trans (map_zero toField).symm)
  exact A.support_nonzero
    ((supportMap_range_eq_bot A.S A.B).mpr ⟨hS, hBzero⟩)

end Gruppen2048.Binary.Third
