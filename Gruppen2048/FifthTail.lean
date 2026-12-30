module

public import Gruppen2048.FifthTwist
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Koordinaten auf der Klassengruppe durch Relatoren

Q werde von q i erzeugt, und jedes Wort, das in Q trivial wird, liege im
normalen Abschluss der Relatoren. Wertet man die Relatoren in der Erweiterung
an den Schnittelementen aus, so erhält man additive Funktionen der Kozykel.
Ein Kozykel, dessen Relatorwerte alle verschwinden, ist ein Rand. Damit
bestimmen endlich viele Werte in A die Klasse, und die Wirkung der Paare
lässt sich an denselben Wörtern ablesen.
-/

@[expose] public section

namespace Gruppen2048.Fifth

variable {Q A : Type} [Group Q] [AddCommGroup A] {φ : Q →* AddAut A} {ι : Type}

open Ext

/-- Auswertung eines Wortes an vorgegebenen Elementen der Erweiterung. -/
def word (f : cocycles φ) (c : ι → A) (q : ι → Q) : FreeGroup ι →* Ext f :=
  FreeGroup.lift fun i => ⟨c i,q i⟩

theorem word_x (f : cocycles φ) (c : ι → A) (q : ι → Q) (w : FreeGroup ι) :
    (word f c q w).x = FreeGroup.lift q w := by
  have : (proj f).comp (word f c q) = FreeGroup.lift q := by
    ext i; simp [word]
  exact DFunLike.congr_fun this w

/-- Der Kernanteil ist in Kozykel und Liftwahl zusammen additiv. -/
theorem word_add (f g : cocycles φ) (c d : ι → A) (q : ι → Q) (w : FreeGroup ι) :
    (word (f+g) (c+d) q w).a = (word f c q w).a + (word g d q w).a := by
  let h : FreeGroup ι →* Ext (f+g) := {
    toFun w := ⟨(word f c q w).a + (word g d q w).a,FreeGroup.lift q w⟩
    map_one' := by refine Ext.ext ?_ ?_ <;> simp
    map_mul' u v := by
      refine Ext.ext ?_ (map_mul _ _ _)
      simp only [map_mul,mul_a,word_x,map_add,AddSubgroup.coe_add,Pi.add_apply]
      abel }
  have : word (f+g) (c+d) q = h := by
    ext i <;> simp [word,h]
  rw [this]; rfl

/-- Die Relatorwerte als Homomorphismus. -/
def tails (q : ι → Q) {J : Type} (r : J → FreeGroup ι) : cocycles φ →+ (J → A) where
  toFun f j := (word f 0 q (r j)).a
  map_zero' := by
    funext j
    have := word_add (0 : cocycles φ) 0 (0 : ι → A) 0 q (r j)
    rw [add_zero,add_zero] at this
    exact left_eq_add.mp this
  map_add' f g := by
    funext j
    have := word_add f g (0 : ι → A) 0 q (r j)
    rwa [add_zero] at this

theorem tails_apply (q : ι → Q) {J : Type} (r : J → FreeGroup ι) (f : cocycles φ) (j : J) :
    tails q r f j = (word f 0 q (r j)).a := rfl

/-- Ein Schnitt, der ein Homomorphismus ist, macht den Kozykel zum Rand. -/
theorem edge_of_split (f : cocycles φ) (σ : Q →* Ext f) (h : ∀ x, (σ x).x = x) :
    f ∈ edges φ := by
  refine ⟨fun x => -(σ x).a,by simp,?_⟩
  funext x y
  have h1 := congrArg Ext.a (map_mul σ x y)
  rw [mul_a,h,h] at h1
  simp only [edge,map_neg,h1]
  abel

variable {J : Type} (q : ι → Q) (r : J → FreeGroup ι)

/-- Die Relatoren präsentieren Q auf den Erzeugern q. -/
structure Presents : Prop where
  onto : Function.Surjective (FreeGroup.lift q)
  exact : (FreeGroup.lift q).ker = Subgroup.normalClosure (Set.range r)

/-- Verschwinden alle Relatorwerte, so ist der Kozykel ein Rand. -/
theorem edge_of_tails (hp : Presents q r) {f : cocycles φ} (hf : tails q r f = 0) :
    f ∈ edges φ := by
  have hr (j : J) : word f 0 q (r j) = 1 := by
    refine Ext.ext (congrFun hf j) ?_
    rw [word_x]
    have : r j ∈ (FreeGroup.lift q).ker := by
      rw [hp.exact]; exact Subgroup.subset_normalClosure ⟨j,rfl⟩
    exact this
  have hle : (FreeGroup.lift q).ker ≤ (word f 0 q).ker := by
    rw [hp.exact]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j,rfl⟩
    exact hr j
  let σ : Q →* Ext f := (FreeGroup.lift q).liftOfSurjective hp.onto ⟨word f 0 q,hle⟩
  refine edge_of_split f σ fun x => ?_
  obtain ⟨w,rfl⟩ := hp.onto x
  have : σ (FreeGroup.lift q w) = word f 0 q w :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨word f 0 q,hle⟩ w
  rw [this,word_x]

/-- Die Relatorwerte bestimmen die Klasse. -/
theorem class_of_tails (hp : Presents q r) {f g : cocycles φ} (h : tails q r f = tails q r g) :
    (QuotientAddGroup.mk f : Classes φ) = QuotientAddGroup.mk g := by
  rw [QuotientAddGroup.eq]
  apply edge_of_tails q r hp
  rw [map_add,map_neg,h,neg_add_cancel]

/-- Zwei Kozykel haben genau dann dieselbe Klasse, wenn sich ihre Relatorwerte
um die Werte eines Randes unterscheiden. -/
theorem class_eq_iff (hp : Presents q r) (f g : cocycles φ) :
    (QuotientAddGroup.mk f : Classes φ) = QuotientAddGroup.mk g ↔
      ∃ e ∈ edges φ, tails q r g = tails q r f + tails q r e := by
  constructor
  · intro h
    rw [QuotientAddGroup.eq] at h
    exact ⟨_,h,by rw [map_add,map_neg]; abel⟩
  · rintro ⟨e,he,h⟩
    rw [← map_add] at h
    rw [← class_of_tails q r hp h.symm,QuotientAddGroup.eq]
    simpa using he

/-- Die Klassengruppe hat höchstens |A|^|J| Elemente. -/
theorem classes_finite (hp : Presents q r) [Finite A] [Finite J] : Finite (Classes φ) := by
  let F : Classes φ → (J → A) := fun c => tails q r (Quotient.out c)
  apply Finite.of_injective F
  intro c d h
  have h1 := class_of_tails q r hp h
  exact (Quotient.out_eq c).symm.trans (h1.trans (Quotient.out_eq d))

/-- Die Wirkung eines Paares auf den Relatorwerten: Man wertet die Relatoren
in der alten Erweiterung an den Urbildern der Erzeuger aus. -/
theorem tails_move (g : pairs φ) (f : cocycles φ) (j : J) :
    tails q r (g • f) j = g.val.2 (word f 0 (fun i => g.val.1.symm (q i)) (r j)).a := by
  let h : Ext f →* Ext (g • f) := {
    toFun u := ⟨g.val.2 u.a,g.val.1 u.x⟩
    map_one' := by refine Ext.ext ?_ ?_ <;> simp
    map_mul' u v := by
      refine Ext.ext ?_ (map_mul g.val.1 _ _)
      simp only [mul_a,mul_x,map_add,pair_eq,move_val,MulEquiv.symm_apply_apply] }
  have : word (g • f) 0 q = h.comp (word f 0 fun i => g.val.1.symm (q i)) := by
    ext i <;> simp [word,h]
  rw [tails_apply,this]; rfl

end Gruppen2048.Fifth
