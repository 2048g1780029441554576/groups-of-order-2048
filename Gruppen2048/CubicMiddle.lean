module

public import Gruppen2048.CubicParent

/-! Die beiden unteren Schichten einer dreistufigen Gruppe bilden eine
kurze exakte Folge abelscher Gruppen. Die Abbildungen werden aus den
beiden gewählten Isomorphismen des Rahmens gewonnen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Frame

variable {G : Type} [Group G] {d e h : ℕ} {s : Family d e} (A : Frame G s h)

def Middle (_ : Frame G s h) := Additive (series G 1)

def sub (a : A.Middle) : series G 1 := Additive.toMul a

instance : AddCommGroup A.Middle where
  __ := (inferInstance : AddGroup (Additive (series G 1)))
  add_comm a b := by
    apply (Additive.toMul (α := series G 1)).injective
    exact Subtype.ext (LastPair.commute (i := 1) A.stop le_rfl (A.sub a) (A.sub b)).eq

def j (a : A.Middle) : G := (A.sub a).val

theorem j_zero : A.j 0 = 1 := rfl

theorem j_add (a b : A.Middle) : A.j (a+b) = A.j a * A.j b := rfl

theorem j_inj : Function.Injective A.j := by
  intro a b he
  apply (Additive.toMul (α := series G 1)).injective
  exact Subtype.ext he

theorem j_range (g : G) : (∃ a, A.j a = g) ↔ A.point g = 0 := by
  rw [A.point_eq]
  constructor
  · rintro ⟨a,rfl⟩
    exact (A.sub a).property
  · intro hg
    exact ⟨Additive.ofMul (⟨g,hg⟩ : series G 1),rfl⟩

def z (w : Vec h) : G := (A.last (Multiplicative.ofAdd w)).val

theorem z_zero : A.z 0 = 1 := by
  change (A.last 1).val = 1
  rw [map_one]; rfl

theorem z_add (v w : Vec h) : A.z (v+w) = A.z v * A.z w := by
  exact congrArg Subtype.val (map_mul A.last (Multiplicative.ofAdd v) (Multiplicative.ofAdd w))

theorem z_inj : Function.Injective A.z := by
  intro v w he
  exact Multiplicative.ofAdd.injective (A.last.injective (Subtype.ext he))

theorem z_central (w : Vec h) (g : G) : g * A.z w = A.z w * g :=
  Subgroup.mem_center_iff.mp
    ((series_last_elementary (i := 2) A.stop).2.1 (A.last (Multiplicative.ofAdd w)).property) g

theorem z_range (g : G) : (∃ w, A.z w = g) ↔ A.q g = 1 := by
  rw [A.q_eq]
  constructor
  · rintro ⟨w,rfl⟩
    exact (A.last (Multiplicative.ofAdd w)).property
  · intro hg
    obtain ⟨v,hv⟩ := A.last.surjective ⟨g,hg⟩
    exact ⟨Multiplicative.toAdd v,congrArg Subtype.val hv⟩

def inc : Vec h →+ A.Middle where
  toFun w := Additive.ofMul (⟨A.z w,series_antitone (show 1 ≤ 2 by decide)
    (A.last (Multiplicative.ofAdd w)).property⟩ : series G 1)
  map_zero' := A.j_inj A.z_zero
  map_add' v w := A.j_inj (A.z_add v w)

theorem j_inc (w : Vec h) : A.j (A.inc w) = A.z w := rfl

theorem inc_inj : Function.Injective A.inc :=
  fun _ _ he => A.z_inj (congrArg A.j he)

theorem point_j (a : A.Middle) : A.point (A.j a) = 0 :=
  (A.j_range _).mp ⟨a,rfl⟩

def proj : A.Middle →+ Vec e where
  toFun a := (A.q (A.j a)).1
  map_zero' := by rw [A.j_zero,map_one]; rfl
  map_add' a b := by
    rw [A.j_add,map_mul]
    change (A.q (A.j a)).1 + (A.q (A.j b)).1 +
      cross s (A.point (A.j a)) (A.point (A.j b)) = _
    rw [A.point_j,A.point_j]
    simp [cross]

theorem q_j (a : A.Middle) : A.q (A.j a) = (A.proj a,0) :=
  Prod.ext rfl (A.point_j a)

theorem proj_surj : Function.Surjective A.proj := by
  intro w
  obtain ⟨g,hg⟩ := A.onto (w,0)
  have he : A.point g = 0 := congrArg (fun p : Twist s => p.2) hg
  obtain ⟨a,rfl⟩ := (A.j_range g).mpr he
  exact ⟨a,congrArg (fun p : Twist s => p.1) hg⟩

theorem inc_exact (a : A.Middle) : A.proj a = 0 ↔ ∃ z, A.inc z = a := by
  have he : A.q (A.j a) = 1 ↔ A.proj a = 0 := by
    rw [A.q_j]
    exact ⟨fun h => congrArg (fun p : Twist s => p.1) h,fun h => Prod.ext h rfl⟩
  rw [← he,← A.z_range]
  exact ⟨fun ⟨w,hw⟩ => ⟨w,A.j_inj hw⟩,fun ⟨w,hw⟩ => ⟨w,congrArg A.j hw⟩⟩

end Gruppen2048.Binary.Third.Frame
