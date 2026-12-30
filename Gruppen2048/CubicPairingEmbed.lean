module

public import Gruppen2048.CubicPairing

/-! Sämtliche Räume (ker y)/I werden in denselben Raum V/I eingebettet.
Die Verkettungsabbildungen erhalten dort nur noch die lineare
Zusatzbedingung, dass y ihr Bild annulliert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

open Gruppen2048.Binary.Third.Interval

variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {k : ℕ}

def common (f : W →ₗ[F] W) (A : First k) (B : KernelSpace k) :
    Submodule F (Vec k →ₗ[F] W) :=
  (vanish f A B).map (homs f A).subtype

theorem mem_common (f : W →ₗ[F] W) (A : First k) (B : KernelSpace k)
    (X : Vec k →ₗ[F] W) :
    X ∈ common f A B ↔ (∀ x, f (X x) = X (A x)) ∧ B ≤ LinearMap.ker X := by
  constructor
  · rintro ⟨Y,hY,rfl⟩
    exact ⟨Y.property,hY⟩
  · rintro ⟨he,hb⟩
    exact ⟨⟨X,he⟩,hb,rfl⟩

theorem embed_count (g : V →ₗ[F] V) (f : W →ₗ[F] W) (j : V →ₗ[F] W)
    (hj : Function.Injective j) (h : ∀ x, j (g x) = f (j x))
    (y : Module.Dual F W) (hy : LinearMap.range j = LinearMap.ker y)
    (A : First k) (B : KernelSpace k) :
    Nat.card (vanish g A B) = Nat.card (LinearMap.ker (test (common f A B) y)) := by
  let L := LinearMap.ker (test (common f A B) y)
  let r : vanish g A B → L := fun X => by
    have hh : j.comp X.val.val ∈ common f A B := by
      refine (mem_common _ _ _ _).mpr ⟨fun x => ?_,fun x hx => ?_⟩
      · change f (j (X.val.val x)) = j (X.val.val (A x))
        rw [← h,(mem_homs _ _ _).mp X.val.property]
      · change j (X.val.val x) = 0
        rw [show X.val.val x = 0 from X.property hx,map_zero]
    refine ⟨⟨j.comp X.val.val,hh⟩,LinearMap.ext fun x => ?_⟩
    exact (show j (X.val.val x) ∈ LinearMap.ker y from
      hy.le (LinearMap.mem_range_self _ _))
  have hi : Function.Injective r := by
    intro X Y hh
    apply Subtype.ext
    apply Subtype.ext
    exact LinearMap.ext fun x => hj (congrArg (fun z : L => z.val.val x) hh)
  have hs : Function.Surjective r := by
    intro Z
    let T := Z.val.val
    have hr (x : Vec k) : T x ∈ LinearMap.range j := by
      rw [hy]
      exact LinearMap.congr_fun (show test _ y Z.val = 0 from Z.property) x
    let X := (LinearEquiv.ofInjective j hj).symm.toLinearMap.comp
      (T.codRestrict (LinearMap.range j) hr)
    have hX (x : Vec k) : j (X x) = T x :=
      congrArg Subtype.val ((LinearEquiv.ofInjective j hj).apply_symm_apply ⟨T x,hr x⟩)
    obtain ⟨ht,hb⟩ := (mem_common f A B T).mp Z.val.property
    have ha : X ∈ homs g A := by
      apply (mem_homs _ _ _).mpr
      intro x
      apply hj
      rw [h,hX,hX,ht]
    have hz : B ≤ LinearMap.ker X := by
      intro x hx
      apply hj
      rw [hX,map_zero]
      exact hb hx
    exact ⟨⟨⟨X,ha⟩,hz⟩,Subtype.ext (Subtype.ext (LinearMap.ext hX))⟩
  exact Nat.card_congr (Equiv.ofBijective r ⟨hi,hs⟩)

def includeSection (I K : Submodule F V) : SectionSpace I K →ₗ[F] (V ⧸ I) :=
  Submodule.mapQ _ _ K.subtype le_rfl

theorem include_inj (I K : Submodule F V) : Function.Injective (includeSection I K) := by
  rw [← LinearMap.ker_eq_bot,eq_bot_iff]
  intro z hz
  obtain ⟨x,rfl⟩ := (I.comap K.subtype).mkQ_surjective z
  exact (mkQ_eq_zero _ x).mpr ((mkQ_eq_zero I x.val).mp hz)

theorem include_map (f : V →ₗ[F] V) (I K : Submodule F V)
    (hi : Stable f I) (hk : Stable f K) (x : SectionSpace I K) :
    includeSection I K (sectionMap f I K hi hk x) =
      induced f I hi (includeSection I K x) := by
  obtain ⟨u,rfl⟩ := (I.comap K.subtype).mkQ_surjective x
  rfl

theorem include_image (I : Submodule F V) (y : Module.Dual F V)
    (hy : I ≤ LinearMap.ker y) :
    LinearMap.range (includeSection I (LinearMap.ker y)) = LinearMap.ker (I.liftQ y hy) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨u,rfl⟩ := (I.comap (LinearMap.ker y).subtype).mkQ_surjective x
    exact u.property
  · obtain ⟨x,rfl⟩ := I.mkQ_surjective z
    intro hx
    exact ⟨(I.comap (LinearMap.ker y).subtype).mkQ ⟨x,hx⟩,rfl⟩

theorem kernel_card (f : V →ₗ[F] V) (I : Submodule F V) (hi : Stable f I)
    (y : Module.Dual F V) (hy : I ≤ LinearMap.ker y) (hk : Stable f (LinearMap.ker y))
    (A : First k) (B : KernelSpace k) :
    Nat.card (vanish (sectionMap f I (LinearMap.ker y) hi hk) A B) =
      Nat.card (LinearMap.ker (test (common (induced f I hi) A B) (I.liftQ y hy))) :=
  embed_count _ _ _ (include_inj _ _) (include_map _ _ _ _ _) _ (include_image I y hy) A B

end Gruppen2048.Binary.Third.Pairing
