module

public import Gruppen2048.CubicFoldExtend

/-! Das Bild der gemeinsamen Abbildung zerfällt in drei Anteile:
das Bild der Rohabbildung, den Normalteil N und den mittleren Anteil,
der die Nebenbedingungen mitführt. Sind für alle drei Anteile Erzeuger
bekannt, so erzeugt ihre Vereinigung das ganze Bild. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {V U R E : Type} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
    [AddCommGroup R] [Module F R] [AddCommGroup E] [Module F E] {k : ℕ}

/-- Der mittlere Anteil: Ein Parameter r liefert seinen Beitrag zur ersten
Komponente und zugleich den Wert der Nebenbedingung. -/
noncomputable def middleMap (q : R →ₗ[F] U →ₗ[F] V) (a : Vec k →ₗ[F] U) (C : R →ₗ[F] E) :
    R →ₗ[F] Output k V × E where
  toFun r := (((q r).comp a,0,0),C r)
  map_add' r s := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · change (q (r + s)).comp a = (q r).comp a + (q s).comp a
      simp only [map_add,LinearMap.add_comp]
    · exact (add_zero (0 : Vec 0 →ₗ[F] V)).symm
    · exact (add_zero (0 : V)).symm
    · exact map_add C r s
  map_smul' c r := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · change (q (c • r)).comp a = c • (q r).comp a
      simp only [map_smul,LinearMap.smul_comp]
    · change (0 : Vec 0 →ₗ[F] V) = c • (0 : Vec 0 →ₗ[F] V)
      exact (smul_zero c).symm
    · change (0 : V) = c • (0 : V)
      exact (smul_zero c).symm
    · exact map_smul C c r

/-- Einbettung der Ausgabe in den ersten Block. -/
noncomputable def generatorInl (k : ℕ) (V E : Type) [AddCommGroup V] [Module F V]
    [AddCommGroup E] [Module F E] : Output k V →ₗ[F] Output k V × E where
  toFun w := (w,0)
  map_add' v w := by
    refine Prod.ext rfl ?_
    exact (add_zero (0 : E)).symm
  map_smul' c w := by
    refine Prod.ext rfl ?_
    change (0 : E) = c • (0 : E)
    exact (smul_zero c).symm

/-- Einbettung von V in die letzte Komponente des ersten Blocks. -/
noncomputable def generatorNormal (k : ℕ) (V E : Type) [AddCommGroup V] [Module F V]
    [AddCommGroup E] [Module F E] : V →ₗ[F] Output k V × E where
  toFun n := ((0,0,n),0)
  map_add' n m := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · exact (add_zero (0 : Vec k →ₗ[F] V)).symm
    · exact (add_zero (0 : Vec 0 →ₗ[F] V)).symm
    · rfl
    · exact (add_zero (0 : E)).symm
  map_smul' c n := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · change (0 : Vec k →ₗ[F] V) = c • (0 : Vec k →ₗ[F] V)
      exact (smul_zero c).symm
    · change (0 : Vec 0 →ₗ[F] V) = c • (0 : Vec 0 →ₗ[F] V)
      exact (smul_zero c).symm
    · rfl
    · change (0 : E) = c • (0 : E)
      exact (smul_zero c).symm

/-- Jeder Wert der gemeinsamen Abbildung ist die Summe der drei Anteile. -/
theorem joined_generator_apply (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (q : R →ₗ[F] U →ₗ[F] V) (a : Vec k →ₗ[F] U) (C : R →ₗ[F] E)
    (X : Vec k →ₗ[F] V) (r : R) (n : N) :
    joined f N A x q a C (X,r,n) =
      generatorInl k V E (raw f A (0 : Vec 0 →ₗ[F] Vec k) x X) +
        generatorNormal k V E (n : V) + middleMap q a C r := by
  have h : (((q r).comp a,0,(n : V)) : Output k V) =
      ((0,0,(n : V)) : Output k V) + (((q r).comp a,0,0) : Output k V) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (zero_add ((q r).comp a)).symm
    · exact (add_zero (0 : Vec 0 →ₗ[F] V)).symm
    · exact (add_zero (n : V)).symm
  refine Prod.ext ?_ ?_
  · change raw f A (0 : Vec 0 →ₗ[F] Vec k) x X + (((q r).comp a,0,(n : V)) : Output k V) =
      raw f A (0 : Vec 0 →ₗ[F] Vec k) x X + ((0,0,(n : V)) : Output k V) +
        (((q r).comp a,0,0) : Output k V)
    rw [add_assoc]
    exact congrArg
      (fun w : Output k V => raw f A (0 : Vec 0 →ₗ[F] Vec k) x X + w) h
  · change C r = (0 : E) + (0 : E) + C r
    simp only [add_zero,zero_add]

/-- Das Bild der gemeinsamen Abbildung als Summe dreier Unterräume. -/
theorem joined_generator_range (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (q : R →ₗ[F] U →ₗ[F] V) (a : Vec k →ₗ[F] U) (C : R →ₗ[F] E) :
    LinearMap.range (joined f N A x q a C) =
      (LinearMap.range (raw f A (0 : Vec 0 →ₗ[F] Vec k) x)).map (generatorInl k V E) ⊔
        N.map (generatorNormal k V E) ⊔ LinearMap.range (middleMap q a C) := by
  -- Die drei Anteile verschwinden jeweils bei der Eingabe null.
  have ho : generatorInl k V E (raw f A (0 : Vec 0 →ₗ[F] Vec k) x 0) = 0 :=
    (congrArg (generatorInl k V E)
      (map_zero (raw f A (0 : Vec 0 →ₗ[F] Vec k) x))).trans (map_zero (generatorInl k V E))
  have hn : generatorNormal k V E ((0 : N) : V) = 0 := map_zero (generatorNormal k V E)
  have hm : middleMap q a C 0 = 0 := map_zero (middleMap q a C)
  apply le_antisymm
  · intro y hy
    obtain ⟨⟨X,r,n⟩,rfl⟩ := hy
    have h1 : generatorInl k V E (raw f A (0 : Vec 0 →ₗ[F] Vec k) x X) ∈
        (LinearMap.range (raw f A (0 : Vec 0 →ₗ[F] Vec k) x)).map (generatorInl k V E) :=
      Submodule.mem_map.mpr ⟨_,LinearMap.mem_range.mpr ⟨X,rfl⟩,rfl⟩
    have h2 : generatorNormal k V E (n : V) ∈ N.map (generatorNormal k V E) :=
      Submodule.mem_map.mpr ⟨(n : V),n.property,rfl⟩
    have h3 : middleMap q a C r ∈ LinearMap.range (middleMap q a C) :=
      LinearMap.mem_range.mpr ⟨r,rfl⟩
    rw [joined_generator_apply]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left h1))
        (Submodule.mem_sup_left (Submodule.mem_sup_right h2)))
      (Submodule.mem_sup_right h3)
  · refine sup_le (sup_le ?_ ?_) ?_
    · intro y hy
      obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hy
      obtain ⟨X,rfl⟩ := LinearMap.mem_range.mp hw
      refine LinearMap.mem_range.mpr
        ⟨(X,0,0),(joined_generator_apply f N A x q a C X 0 0).trans ?_⟩
      rw [hn,hm,add_zero,add_zero]
    · intro y hy
      obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hy
      refine LinearMap.mem_range.mpr
        ⟨(0,0,⟨v,hv⟩),(joined_generator_apply f N A x q a C 0 0 ⟨v,hv⟩).trans ?_⟩
      rw [ho,hm,zero_add,add_zero]
    · intro y hy
      obtain ⟨r,rfl⟩ := LinearMap.mem_range.mp hy
      refine LinearMap.mem_range.mpr
        ⟨(0,r,0),(joined_generator_apply f N A x q a C 0 r 0).trans ?_⟩
      rw [ho,hn,add_zero,zero_add]

/-- Aus Erzeugern der drei Anteile entsteht ein Erzeugendensystem des
Bildes der gemeinsamen Abbildung. -/
theorem joined_span (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : Vec k)
    (q : R →ₗ[F] U →ₗ[F] V) (a : Vec k →ₗ[F] U) (C : R →ₗ[F] E)
    (S : Set (Output k V)) (T : Set (Output k V × E)) (D : Set V)
    (hs : LinearMap.range (raw f A (0 : Vec 0 →ₗ[F] Vec k) x) = Submodule.span F S)
    (ht : LinearMap.range (middleMap q a C) = Submodule.span F T)
    (hd : N = Submodule.span F D) :
    LinearMap.range (joined f N A x q a C) =
      Submodule.span F (((fun w : Output k V => (w,(0 : E))) '' S) ∪
        ((fun n : V => (((0,0,n) : Output k V),(0 : E))) '' D) ∪ T) := by
  -- Lineare Einbettungen führen Erzeuger in Erzeuger über.
  have h1 : (LinearMap.range (raw f A (0 : Vec 0 →ₗ[F] Vec k) x)).map (generatorInl k V E) =
      Submodule.span F ((fun w : Output k V => (w,(0 : E))) '' S) := by
    rw [hs]
    exact Submodule.map_span (generatorInl k V E) S
  have h2 : N.map (generatorNormal k V E) =
      Submodule.span F ((fun n : V => (((0,0,n) : Output k V),(0 : E))) '' D) := by
    rw [hd]
    exact Submodule.map_span (generatorNormal k V E) D
  rw [joined_generator_range,h1,h2,ht,Submodule.span_union,Submodule.span_union]

end Gruppen2048.Binary.Third.Pairing.Fold
