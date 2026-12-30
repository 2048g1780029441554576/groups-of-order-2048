module

public import Gruppen2048.CubicTensorMotion
public import Gruppen2048.CubicYChange
public import Gruppen2048.CubicYSurj
public import Gruppen2048.CubicYFlag
public import Gruppen2048.CubicRowSpace

/-! Die Fixpunkte werden durch symmetrische Formen und den Träger
der Wirkung und der Quadrate auf der mittleren Schicht gezählt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e : ℕ}

abbrev SymmForm (d : ℕ) :=
  {Y : Covec d →ₗ[F] Module.Dual F (Covec d) // ∀ l m, Y l m = Y m l}

def supportMap (S : Vec e →ₗ[F] Vec 1) (B : ActionData d e 1) :
    Vec e →ₗ[F] (Covec d × F) := (scalarAction B).flip.prod (toField.comp S)

def supported (Y : SymmForm d) (L : Submodule F (Covec d × F)) : Prop :=
  ∀ p ∈ L, ∀ m, Y.val p.1 m = p.2 * Y.val m m

theorem support_iff (Y : SymmForm d) (L : Submodule F (Covec d × F)) :
    supported Y L ↔
      ∃ b : Covec d, (∀ m, Y.val b m = Y.val m m) ∧
        ∃ U : Submodule F (Covec d), U ≤ LinearMap.ker Y.val ∧
          (L = Flag.flat U ∨ ∃ r ∈ LinearMap.ker Y.val, L = Flag.skew U (b+r)) := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := Flag.exists_diag Y.val Y.property
    exact ⟨b,hb,(Flag.flag_iff_exists Y.val L hb).mp h⟩
  · rintro ⟨b,hb,h⟩
    exact (Flag.flag_iff_exists Y.val L hb).mpr h

def preservesForm (P : Vec d ≃ₗ[F] Vec d) (Y : SymmForm d) : Prop :=
  ∀ l m, Y.val (pullForm P l) (pullForm P m) = Y.val l m

namespace Datum

variable (A : Datum d e 1) (g : A.stabilizer)

def supportSpace : Submodule F (Covec d × F) := LinearMap.range (supportMap A.S A.B)

theorem supported_iff (Y : SymmForm d) :
    supported Y A.supportSpace ↔
      ∀ w m, Y.val (leg A.B w) m = toField (A.S w) * Y.val m m := by
  exact ⟨fun h w m => h _ (LinearMap.mem_range_self _ w) m, by
    rintro h _ ⟨w,rfl⟩ m
    exact h w m⟩

def goodForm (Y : SymmForm d) : Prop :=
  (middleSpace A.s ≤ LinearMap.ker (ofForm Y.val) ∧ supported Y A.supportSpace) ∧
    preservesForm g.val.1 Y

theorem dual_iff_good (y : Coval d) :
    A.DualFixed g y ↔ A.goodForm g (dualFormEquiv y) := by
  rw [DualFixed,dual_motion_iff,middle_ker_iff,dual_change_iff,goodForm,A.supported_iff]
  change _ ↔ (middleSpace A.s ≤ LinearMap.ker (ofForm (dualForm y)) ∧ _) ∧ _
  rw [ofForm_dualForm]
  rfl

theorem fixed_form : Nat.card (MulAction.fixedBy A.space g) =
    Nat.card {Y : SymmForm d // A.goodForm g Y} := by
  rw [A.fixed_dual]
  exact Nat.card_congr (Equiv.subtypeEquiv dualFormEquiv (A.dual_iff_good g))

noncomputable def formMass : ℕ :=
  let := Fintype.ofFinite A.stabilizer
  ∑ j : A.stabilizer, Nat.card {Y : SymmForm d // A.goodForm j Y}

theorem mass_eq_formMass : A.mass = A.formMass := by
  unfold mass formMass
  exact Finset.sum_congr rfl fun j _ => A.fixed_form j

noncomputable def formSum (d e : ℕ) : ℕ :=
  let := Fintype.ofFinite (BaseTypes d e 1)
  ∑ i : BaseTypes d e 1, i.out.formMass / Nat.card i.out.stabilizer

theorem profile_form_sum (hs : d+e+1 = 11) (hd : 0 < d) (he : 0 < e) :
    profileCount [d,e,1] = formSum d e := by
  rw [profile_orbit_sum hs hd he (by decide)]
  unfold formSum orbitSum
  exact Finset.sum_congr rfl fun i _ => by rw [mass_eq_formMass]

end Datum

end Gruppen2048.Binary.Third
