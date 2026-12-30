module

public import Gruppen2048.CubicYSum

/-! Transport des Trägers unter einem Basiswechsel. Ist die letzte Schicht
eindimensional, so ist die Verträglichkeit eines Basiswechsels mit Quadraten
und Wirkung gleichwertig zur Verträglichkeit mit den Trägerabbildungen.
Die Trägerbedingung an symmetrische Formen wird dabei mitgeführt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

/-- Rückzug auf den Linearformen, Identität auf dem skalaren Anteil. -/
def pullPair (P : Vec d ≃ₗ[F] Vec d) : (Covec d × F) →ₗ[F] (Covec d × F) where
  toFun p := (pullForm P p.1,p.2)
  map_add' _ _ := Prod.ext (LinearMap.ext fun _ => rfl) rfl
  map_smul' _ _ := Prod.ext (LinearMap.ext fun _ => rfl) rfl

theorem pullPair_apply (P : Vec d ≃ₗ[F] Vec d) (p : Covec d × F) :
    pullPair P p = (pullForm P p.1,p.2) := rfl

/-- Jede Linearform ist ein Rückzug. -/
theorem pullPair_form_exists (P : Vec d ≃ₗ[F] Vec d) (m : Covec d) :
    ∃ n : Covec d, pullForm P n = m := by
  refine ⟨m.comp P.toLinearMap,LinearMap.ext fun x => ?_⟩
  change m (P (P.symm x)) = m x
  rw [LinearEquiv.apply_symm_apply]

/-- Die Trägerbedingung ist mit dem Rückzug eines beliebigen Unterraums
verträglich, sofern die symmetrischen Formen ineinander übergehen. -/
theorem supported_pullPair {P : Vec d ≃ₗ[F] Vec d} {Y Y' : SymmForm d}
    (hY : ∀ l m, Y'.val (pullForm P l) (pullForm P m) = Y.val l m)
    (L : Submodule F (Covec d × F)) :
    supported Y' (L.map (pullPair P)) ↔ supported Y L := by
  constructor
  · intro h p hp m
    have hm := h (pullPair P p) (Submodule.mem_map.mpr ⟨p,hp,rfl⟩) (pullForm P m)
    change Y'.val (pullForm P p.1) (pullForm P m) =
      p.2 * Y'.val (pullForm P m) (pullForm P m) at hm
    rw [hY p.1 m,hY m m] at hm
    exact hm
  · intro h p hp m
    obtain ⟨q,hq,rfl⟩ := Submodule.mem_map.mp hp
    obtain ⟨n,rfl⟩ := pullPair_form_exists P m
    change Y'.val (pullForm P q.1) (pullForm P n) =
      q.2 * Y'.val (pullForm P n) (pullForm P n)
    rw [hY q.1 n,hY n n]
    exact h q hq n

namespace Datum

variable {A D : Datum d e 1} {g : Changes3 d e 1}

/-- Die Quadrate stimmen überein, da die letzte Schicht starr ist. -/
theorem Admits.support_square (h : A.Admits D g) (w : Vec e) :
    A.S w = D.S (g.2.1 w) := by
  have hg : Layers.Model.Graded A.base D.base A.s D.s g.1 g.2.1 g.2.2 := h
  have hs : g.2.2 (A.S w) = D.S (g.2.1 w) := hg.square_eq w
  exact (scalarEquiv_triv g.2.2 (A.S w)).symm.trans hs

/-- Die Wirkungen stimmen überein, da die letzte Schicht starr ist. -/
theorem Admits.support_action (h : A.Admits D g) (x : Vec d) (w : Vec e) :
    A.B x w = D.B (g.1 x) (g.2.1 w) := by
  have hg : Layers.Model.Graded A.base D.base A.s D.s g.1 g.2.1 g.2.2 := h
  have ha : g.2.2 (A.B x w) = D.B (g.1 x) (g.2.1 w) := hg.action_eq x w
  exact (scalarEquiv_triv g.2.2 (A.B x w)).symm.trans ha

/-- Ein zulässiger Basiswechsel vertauscht mit den Trägerabbildungen. -/
theorem Admits.support (h : A.Admits D g) (w : Vec e) :
    pullPair g.1 (supportMap A.S A.B w) = supportMap D.S D.B (g.2.1 w) := by
  refine Prod.ext (LinearMap.ext fun x => ?_) ?_
  · change toField (A.B (g.1.symm x) w) = toField (D.B x (g.2.1 w))
    have ha := Admits.support_action h (g.1.symm x) w
    rw [LinearEquiv.apply_symm_apply] at ha
    rw [ha]
  · change toField (A.S w) = toField (D.S (g.2.1 w))
    rw [Admits.support_square h w]

/-- Der Träger wird auf den Träger abgebildet. -/
theorem Admits.map_support (h : A.Admits D g) :
    A.supportSpace.map (pullPair g.1) = D.supportSpace := by
  apply le_antisymm
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Submodule.mem_map.mp hp
    obtain ⟨w,rfl⟩ := LinearMap.mem_range.mp hq
    rw [Admits.support h w]
    exact LinearMap.mem_range_self (supportMap D.S D.B) (g.2.1 w)
  · intro p hp
    obtain ⟨w,rfl⟩ := LinearMap.mem_range.mp hp
    refine Submodule.mem_map.mpr ⟨supportMap A.S A.B (g.2.1.symm w),
      LinearMap.mem_range_self (supportMap A.S A.B) (g.2.1.symm w),?_⟩
    rw [Admits.support h (g.2.1.symm w),LinearEquiv.apply_symm_apply]

/-- Zulässigkeit bedeutet genau Verträglichkeit mit den quadratischen
Abbildungen und mit den Trägerabbildungen. -/
theorem admits_iff_support (A D : Datum d e 1) (g : Changes3 d e 1) :
    A.Admits D g ↔ (∀ x, g.2.1 (quad A.s x) = quad D.s (g.1 x)) ∧
      ∀ w, pullPair g.1 (supportMap A.S A.B w) = supportMap D.S D.B (g.2.1 w) := by
  constructor
  · intro h
    have hg : Layers.Model.Graded A.base D.base A.s D.s g.1 g.2.1 g.2.2 := h
    exact ⟨hg.quad_eq,fun w => Admits.support h w⟩
  · rintro ⟨hq,hs⟩
    -- Die zweite Komponente liefert die Quadrate.
    have hsq : ∀ w, A.S w = D.S (g.2.1 w) := by
      intro w
      have hw := congrArg Prod.snd (hs w)
      change toField (A.S w) = toField (D.S (g.2.1 w)) at hw
      exact toField_inj hw
    -- Die erste Komponente liefert die Wirkung.
    have hact : ∀ x w, A.B x w = D.B (g.1 x) (g.2.1 w) := by
      intro x w
      have hw := congrArg Prod.fst (hs w)
      have hx := LinearMap.congr_fun hw (g.1 x)
      change toField (A.B (g.1.symm (g.1 x)) w) =
        toField (D.B (g.1 x) (g.2.1 w)) at hx
      rw [LinearEquiv.symm_apply_apply] at hx
      exact toField_inj hx
    have hg : Layers.Model.Graded A.base D.base A.s D.s g.1 g.2.1 g.2.2 :=
      { quad_eq := hq
        square_eq := fun w => (scalarEquiv_triv g.2.2 (A.S w)).trans (hsq w)
        action_eq := fun x w => (scalarEquiv_triv g.2.2 (A.B x w)).trans (hact x w) }
    exact hg

/-- Die Trägerbedingung bleibt unter einem zulässigen Basiswechsel erhalten,
wenn die symmetrische Form mittransportiert wird. -/
theorem Admits.supported_transport (h : A.Admits D g) {Y Y' : SymmForm d}
    (hY : ∀ l m, Y'.val (pullForm g.1 l) (pullForm g.1 m) = Y.val l m) :
    supported Y A.supportSpace ↔ supported Y' D.supportSpace := by
  rw [← Admits.map_support h]
  exact (supported_pullPair hY A.supportSpace).symm

end Datum

end Gruppen2048.Binary.Third
