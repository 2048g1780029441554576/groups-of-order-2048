module

public import Gruppen2048.LayerFrame
public import Gruppen2048.CubicSolveClasses
public import Gruppen2048.CubicSolveMove

/-! Skalarer Kopplungsraum mit der Hilfsvariablen D. Volle Kopplungen
geben k-Ebenen. Enthaltensein der Ebenen liefert bereits den oberen
Basiswechsel. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third

variable {d e h k : ℕ} {A B : Datum d e h}
  {P : First d} {Q : First e} {Z : First h}

def reindex (M : ActionData d h k) (P : First d) (Z : First h) : ActionData d h k where
  toFun x := (M (P x)).comp Z.toLinearMap
  map_add' x y := by rw [map_add,map_add,LinearMap.add_comp]
  map_smul' c x := by rw [map_smul,map_smul,LinearMap.smul_comp,RingHom.id_apply]

def pull (p : A.Admits B (P,Q,Z)) (b : Next B k) : Next A k where
  T := b.T.comp Z.toLinearMap
  C := reindex b.C P Z
  D := reindex b.D Q Q
  full := by
    refine top_unique ?_
    rw [← show AddSubgroup.closure _ = ⊤ from b.full]
    apply AddSubgroup.closure_mono
    rintro _ (⟨w,rfl⟩ | ⟨x,w,rfl⟩)
    · obtain ⟨v,rfl⟩ := Z.surjective w
      exact Or.inl ⟨v,rfl⟩
    · obtain ⟨v,rfl⟩ := Z.surjective w
      obtain ⟨y,rfl⟩ := P.surjective x
      exact Or.inr ⟨y,v,rfl⟩
  laws := by
    have hq : ∀ x, Q (quad A.s x) = quad B.s (P x) := p.quad_eq
    have hs : ∀ w, Z (A.S w) = B.S (Q w) := p.square_eq
    have hb : ∀ x w, Z (A.B x w) = B.B (P x) (Q w) := p.action_eq
    constructor
    · exact fun w => b.laws.alt (Q w)
    · intro v w
      change b.C (P v) (Z (A.S w)) = b.T (Z (A.B v w))
      rw [hs,hb,b.laws.first]
    · intro v w
      change b.D (Q (quad A.s v)) (Q w) =
        b.T (Z (A.B v w)) + b.C (P v) (Z (A.B v w))
      rw [hq,hb,b.laws.second]

theorem pull_link (p : A.Admits B (P,Q,Z)) (b : Next B k) :
    Link ⟨A,pull p b⟩ ⟨B,b⟩ P :=
  ⟨Q,Z,MulEquiv.refl _,p,fun _ => rfl,fun _ _ => rfl⟩

abbrev Ambient (d e h : ℕ) := Scalars d h × ActionData e e 1

instance finite_ambient : Finite (Ambient d e h) := by
  have : Finite (ActionData e e 1) := Module.finite_of_finite F
  unfold Ambient
  infer_instance

instance fin_ambient : Module.Finite F (Ambient d e h) := Module.Finite.of_finite

def allowed (A : Datum d e h) : Submodule F (Ambient d e h) where
  carrier := {u | Equations A.s A.S A.B u.1.1 u.1.2 u.2}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' {u v} hu hv := by
    constructor
    · intro w
      change u.2 w w + v.2 w w = 0
      rw [hu.alt,hv.alt,zero_add]
    · intro x w
      exact congrArg₂ (· + ·) (hu.first x w) (hv.first x w)
    · intro x w
      change u.2 _ _ + v.2 _ _ = (_ + _) + (_ + _)
      rw [hu.second,hv.second,add_add_add_comm]
  smul_mem' c u hu := by
    rcases scalar_cases c with rfl | rfl
    · rw [zero_smul]
      constructor <;> intros <;> simp
    · rwa [one_smul]

def dual (a : Next A k) : Module.Dual F (Vec k) →ₗ[F] Ambient d e h :=
  (solvePair a.T a.C).prod ((LinearMap.snd _ _ _).comp
    (solvePair (0 : Vec e →ₗ[F] Vec k) a.D))

def plane (a : Next A k) := LinearMap.range (dual a)

theorem plane_le (a : Next A k) : plane a ≤ allowed A := by
  rintro _ ⟨f,rfl⟩
  constructor
  · intro w
    funext j
    change f (a.D w w) = 0
    rw [a.laws.alt,map_zero]
  · intro v w
    funext j
    exact congrArg f (a.laws.first v w)
  · intro v w
    funext j
    exact (congrArg f (a.laws.second v w)).trans (map_add f _ _)

theorem plane_dim (a : Next A k) : Module.finrank F (plane a) = k := by
  have hi : Function.Injective (dual a) := fun _ _ he =>
    (full_iff_solve _ _).mp a.full (congrArg Prod.fst he)
  rw [plane,LinearMap.finrank_range_of_inj hi,Subspace.dual_finrank_eq,
    Module.finrank_pi,Fintype.card_fin]

theorem enough (a : Next A k) : k ≤ Module.finrank F (allowed A) := by
  rw [← plane_dim a]
  exact Submodule.finrank_mono (plane_le a)

def mult (U : First k) : V k ≃* V k where
  toFun v := Multiplicative.ofAdd (U v.toAdd)
  invFun v := Multiplicative.ofAdd (U.symm v.toAdd)
  left_inv v := congrArg Multiplicative.ofAdd (U.symm_apply_apply v.toAdd)
  right_inv v := congrArg Multiplicative.ofAdd (U.apply_symm_apply v.toAdd)
  map_mul' x y := congrArg Multiplicative.ofAdd (map_add U x.toAdd y.toAdd)

theorem link_of_le (a b : Next A k) (hle : plane b ≤ plane a) :
    Link ⟨A,a⟩ ⟨A,b⟩ 1 := by
  have hh (i : Fin k) : ∃ f, dual a f = dual b (LinearMap.proj i) :=
    hle (LinearMap.mem_range_self _ _)
  choose f hf using hh
  let L : Vec k →ₗ[F] Vec k := LinearMap.pi f
  have ht (w) : L (a.T w) = b.T w := by
    funext i
    exact congrFun (LinearMap.congr_fun (congrArg (fun u => u.1.1) (hf i)) w) 0
  have hc (x w) : L (a.C x w) = b.C x w := by
    funext i
    exact congrFun (LinearMap.congr_fun
      (LinearMap.congr_fun (congrArg (fun u => u.1.2) (hf i)) x) w) 0
  have hs : Function.Surjective L := by
    have le : AddSubgroup.closure (Set.range b.T ∪ {z | ∃ x w, b.C x w = z}) ≤
        L.toAddMonoidHom.range := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ (⟨w,rfl⟩ | ⟨x,w,rfl⟩)
      · exact ⟨_,ht w⟩
      · exact ⟨_,hc x w⟩
    rw [show AddSubgroup.closure _ = ⊤ from b.full] at le
    exact fun z => le (AddSubgroup.mem_top z)
  let U := LinearEquiv.ofBijective L ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
  exact ⟨1,1,mult U,Datum.Admits.refl _,fun z => congrArg Multiplicative.ofAdd (ht z),
    fun x z => congrArg Multiplicative.ofAdd (hc x z)⟩

private theorem same {W : Type} [AddCommMonoid W] [Module F W] [Module.Finite F W]
    {U V : Submodule F W} (h : U ≤ V) (hu : Module.finrank F U = k)
    (hv : Module.finrank F V ≤ k) : U = V := by
  let _ := Module.addCommMonoidToAddCommGroup F (M := W)
  exact Submodule.eq_of_le_of_finrank_le (S₁ := U) (S₂ := V) h (hv.trans_eq hu.symm)

theorem unique (a b : Next A k) (hd : Module.finrank F (allowed A) ≤ k) :
    Link ⟨A,a⟩ ⟨A,b⟩ 1 := by
  have he := same (W := Ambient d e h) (k := k) (U := plane a) (V := allowed A) (plane_le a) (plane_dim a) hd
  exact link_of_le _ _ ((plane_le b).trans_eq he.symm)

#print axioms pull_link
#print axioms enough
#print axioms unique

end Gruppen2048.Binary.Fourth.Layer.Orb
