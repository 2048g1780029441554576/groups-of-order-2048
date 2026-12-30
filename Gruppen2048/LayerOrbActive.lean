module

public import Gruppen2048.LayerOrbTopMass
public import Gruppen2048.CubicSupportGroup

/-! Die unbenutzten Argumente von q spielen für beide Bahntests
keine Rolle. Ein vorhandener BlockData-Nachweis kann unverändert
verwendet werden. Alternativ genügt die Bestimmung des Radikals. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Wide

variable {d e h k r n : ℕ} {E : Split d r n}
  {A B : Datum d e h} {P R : First d} {Q : First e} {Z : First h}
  {s : Family d e}

def Supported (E : Split d r n) (s : Family d e) : Prop :=
  ∀ x y, (E x).1 = (E y).1 → quad s x = quad s y

def Essential (E : Split d r n) (s : Family d e) : Prop :=
  ∀ x, (∀ y, quad s (y+x) = quad s y) → (E x).1 = 0

theorem Supported.period (hu : Supported E s) {x : Vec d} (h : (E x).1 = 0) (y : Vec d) :
    quad s (y+x) = quad s y := hu _ _ (by rw [map_add,Prod.fst_add,h,add_zero])

theorem Supported.action (hu : Supported E A.s) {x y : Vec d}
    (hxy : (E x).1 = (E y).1) : A.B x = A.B y := by
  let z := x-y
  have hz : (E z).1 = 0 := by simp [z,hxy]
  have hb : A.B z = 0 := by
    apply tensor_quad_ext A.s
    intro v
    have hh := hu.period hz v
    have h0 := hu.period hz 0
    rw [zero_add,quad_zero] at h0
    rw [motion_quad_add,h0,add_zero] at hh
    have hp := add_left_cancel (hh.trans (add_zero _).symm)
    have hc := A.ok v z
    rw [hp,map_zero,map_zero,zero_add,zero_add] at hc
    exact hc
  exact sub_eq_zero.mp ((map_sub A.B x y).symm.trans hb)

theorem Supported.coupling {b : Frame d e h k} (hu : Supported E b.1.s) {x y : Vec d}
    (hxy : (E x).1 = (E y).1) : b.2.C x = b.2.C y := by
  have hz : (E (x-y)).1 = 0 := by simp [hxy]
  exact sub_eq_zero.mp ((map_sub b.2.C x y).symm.trans (unused b _ (hu.period hz)))

theorem Supported.admits (hu : Supported E B.s)
    (he : ∀ x, (E (P x)).1 = (E (R x)).1)
    (hp : A.Admits B (P,Q,Z)) : A.Admits B (R,Q,Z) :=
  ⟨fun x => (hp.quad_eq x).trans (hu _ _ (he x)),hp.square_eq,
    fun x w => (hp.action_eq x w).trans (LinearMap.congr_fun (hu.action (he x)) (Q w))⟩

theorem Supported.link {a b : Frame d e h k} (hu : Supported E b.1.s)
    (he : ∀ x, (E (P x)).1 = (E (R x)).1)
    (hp : Link a b P) : Link a b R := by
  obtain ⟨Q,Z,U,hg,ht,hc⟩ := hp
  refine ⟨Q,Z,U,hu.admits he hg,ht,fun x z => ?_⟩
  rw [hc,hu.coupling (b := b) (he x)]

theorem active (hu : Supported E s) (hn : Essential E s)
    (hp : P ∈ parent s) : ∃ T : First r, ∀ x, (E (P x)).1 = T (E x).1 := by
  obtain ⟨Q,hQ⟩ := (middle_match_iff s s P).mp hp
  have iff0 (x : Vec d) : (E (P x)).1 = 0 ↔ (E x).1 = 0 := by
    constructor
    · intro hx
      apply hn
      intro y
      apply Q.injective
      rw [hQ,hQ,map_add,hu.period hx]
    · intro hx
      apply hn
      intro y
      obtain ⟨v,rfl⟩ := P.surjective y
      rw [← map_add,← hQ,← hQ,hu.period hx]
  let L := (LinearMap.fst F (Vec r) (Vec n)).comp E.toLinearMap
  let M := E.symm.toLinearMap.comp (LinearMap.inl F (Vec r) (Vec n))
  have lm (x : Vec r) : L (M x) = x := congrArg Prod.fst (E.apply_symm_apply (x,0))
  let T := L.comp (P.toLinearMap.comp M)
  have hi : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact (lm x).symm.trans ((iff0 (M x)).mp hx)
  refine ⟨LinearEquiv.ofBijective T (Finite.injective_iff_bijective.mp hi),fun x => ?_⟩
  change L (P x) = L (P (M (L x)))
  apply sub_eq_zero.mp
  rw [← map_sub,← map_sub]
  apply (iff0 _).mpr
  change L (x - M (L x)) = 0
  rw [map_sub,lm,sub_self]

theorem blocks
    {t : Family (r+n) e} (ht : Third.Support.Upper (r := r) (n := n) t)
    (hn : Essential (Three.coords r n) t) :
    BlockData t (Three.coords r n) (Subtype.val : Third.Support.TopGroup t → First r) := by
  refine ⟨Subtype.val_injective,fun P => ⟨fun hp => ?_,?_⟩⟩
  · obtain ⟨T,hT⟩ := active (E := Three.coords r n) ht hn hp
    obtain ⟨Q,hQ⟩ := (middle_match_iff t t P).mp hp
    have hm : T ∈ Third.Support.TopGroup (r := r) (n := n) t := by
      change block (Three.coords r n) T 1 0 ∈ parent t
      apply (middle_match_iff t t _).mpr
      exact ⟨Q,fun x => (hQ x).trans (ht _ _ (by rw [hT,block_apply]))⟩
    exact ⟨⟨T,hm⟩,hT⟩
  · rintro ⟨T,hT⟩
    obtain ⟨c,b,rfl⟩ := exists_block _ P T.val hT
    exact Third.Support.block_mem ht T c b

#print axioms Supported.link
#print axioms blocks

end Gruppen2048.Binary.Fourth.Layer.Orb
