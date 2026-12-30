module

public import Gruppen2048.CubicSupportLaw
public import Gruppen2048.CubicWideRank

/-! Ein Fixpunkt über der universellen letzten Schicht liefert Fixpunkte
für alle Quotienten. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Layers Layers.Model

variable {d e k h : ℕ} {S : Vec e →ₗ[F] Vec k} {S' : Vec e →ₗ[F] Vec h}

def push (p : Vec k →ₗ[F] Vec h) (hS : ∀ v, S' v = p (S v)) : Carrier S →+ Carrier S' where
  toFun x := carrierPair S' (carrierBase x) (p (carrierFibre x))
  map_zero' := carrier_ext rfl (map_zero p)
  map_add' x y := by
    apply carrier_ext
    · rfl
    · simp only [carrierFibre_pair,carrierFibre_add,carrierBase_pair,map_add,carrierTwist,hS]

variable {p : Vec k →ₗ[F] Vec h} (hS : ∀ v, S' v = p (S v))

theorem push_inc (z : Vec k) :
    push p hS ((standardLayers S).inc z) = (standardLayers S').inc (p z) := rfl

theorem push_proj (x : Carrier S) :
    (standardLayers S').proj (push p hS x) = (standardLayers S).proj x := rfl

variable {B : ActionData d e k} {B' : ActionData d e h} {t : Vec d → Vec d → Carrier S}
  {s : Family d e}

theorem push_law (hB : ∀ x v, B' x v = p (B x v)) (u : (standardLayers S).Law B t) :
    (standardLayers S').Law B' (fun x y => push p hS (t x y)) := by
  refine ⟨fun x y z => ?_,fun x => ?_,fun x => ?_⟩
  · have hh := congrArg (push p hS) (u.cocycle x y z)
    rw [map_sub,map_sub,map_add,push_inc,← hB] at hh
    exact hh
  · rw [u.left,map_zero]
  · rw [u.right,map_zero]

theorem push_iso (Q : First e) (Y : First k) (Z : First h)
    (hZ : ∀ z, Z (p z) = p (Y z)) (hs : ∀ v, Z (S' v) = S' (Q v)) (f : Carrier S ≃+ Carrier S)
    (hi : ∀ z, f ((standardLayers S).inc z) = (standardLayers S).inc (Y z))
    (hp : ∀ b, (standardLayers S).proj (f b) = Q ((standardLayers S).proj b)) :
    ∃ g : Carrier S' ≃+ Carrier S',
      (∀ z, g ((standardLayers S').inc z) = (standardLayers S').inc (Z z)) ∧
      (∀ b, (standardLayers S').proj (g b) = Q ((standardLayers S').proj b)) ∧
      ∀ b, g (push p hS b) = push p hS (f b) := by
  let L := standardLayers S
  let K := standardLayers S'
  obtain ⟨g,gi,gp⟩ := K.transport_kernel K Q Z hs
  have hex (b : Carrier S) : ∃ z, K.inc z = push p hS (f b) - g (push p hS b) := by
    apply (K.exact _).mp
    rw [map_sub,gp]
    change L.proj (f b) - Q (L.proj b) = 0
    rw [hp,sub_self]
  choose r hr using hex
  have ha (x y : Carrier S) : r (x+y) = r x + r y := by
    apply K.inj
    rw [map_add,hr,hr,hr,map_add,map_add,map_add,map_add]
    abel
  have h0 (z : Vec k) : r (L.inc z) = 0 := by
    apply K.inj
    rw [hr,hi,push_inc,push_inc,gi,hZ,sub_self,map_zero]
  have hb (b : Carrier S) : r b = r (carrierPair S (carrierBase b) 0) := by
    have he : b = carrierPair S (carrierBase b) 0 + L.inc (carrierFibre b) := by
      apply carrier_ext
      · exact (add_zero _).symm
      · rw [carrierFibre_add]
        change _ = 0 + carrierFibre b + carrierTwist S (carrierBase b) 0
        rw [carrierTwist_zero_right,add_zero,zero_add]
    conv_lhs => rw [he,ha,h0,add_zero]
  obtain ⟨U,hU⟩ := linear_of_additive (fun v : Vec e => r (carrierPair S v 0)) (by
    intro x y
    change r _ = r _ + r _
    rw [← ha]
    exact (hb (carrierPair S x 0 + carrierPair S y 0)).symm)
  obtain ⟨m,mi,mp,hm⟩ := K.kernel_variation K Q Z g gi gp U
  refine ⟨m,mi,mp,fun b => ?_⟩
  rw [hm,push_proj,hU]
  change g _ + K.inc (r (carrierPair S (carrierBase b) 0)) = _
  rw [← hb,hr]
  abel

/-- Der Fixpunktsatz für alle Quotienten zugleich. -/
theorem fixed_of_fixer (A : Datum d e h) (hs : A.s = s) (hf : Full S B)
    (hS : ∀ v, A.S v = p (S v)) (hB : ∀ x v, A.B x v = p (B x v))
    (u : (standardLayers S).Law B t) (hu : Over u s) (g : A.stabilizer)
    (hg : g.val.1 ∈ fixer u s) : ∃ x : A.space, g • x = x := by
  subst hs
  obtain ⟨⟨P,Q,Z⟩,hq⟩ := g
  change A.Admits A (P,Q,Z) at hq
  obtain ⟨Q',Y,f,l,w⟩ := hg
  change Witness u u A.s A.s P Q' Y f l at w
  have hQ := middle_match_unique A.s A.s P Q Q' hq.quad_eq w.quad_eq
  subst hQ
  have hz : Z.toLinearMap.comp p = p.comp Y.toLinearMap := by
    apply solve_values_ext hf
    · intro v
      change Z (p (S v)) = p (Y (S v))
      have h1 : Z (A.S v) = A.S (Q v) := hq.square_eq v
      rw [← hS,h1,hS]
      exact congrArg p (w.square_eq v).symm
    · intro x v
      change Z (p (B x v)) = p (Y (B x v))
      have h1 : Z (A.B x v) = A.B (P x) (Q v) := hq.action_eq x v
      rw [← hB,h1,hB]
      exact congrArg p (w.action_eq x v).symm
  have hu' : Over (push_law hS hB u) A.s := fun x y => hu x y
  obtain ⟨m,mi,mp,hm⟩ := push_iso hS Q Y Z (fun z => LinearMap.congr_fun hz z) hq.square_eq f
    w.inc_eq w.proj_eq
  obtain ⟨a,ha,_⟩ := diagonal_param A.over_base hu'
  refine ⟨A.point a,(A.smul_iff _ _ _).mpr ⟨m,l,⟨⟨hq.quad_eq,hq.square_eq,hq.action_eq⟩,
    mi,mp,w.zero,w.cross_eq,?_⟩⟩⟩
  intro x
  change m (A.kernel.shifted A.start a x x) =
    A.kernel.inc (A.S (l x) + A.B (P x) (l x)) + A.kernel.shifted A.start a (P x) (P x)
  rw [shifted_diag,shifted_diag,← ha,← ha,hm,w.diag_eq,map_add,push_inc,map_add,hS,hB]
  rfl

#print axioms fixed_of_fixer

end Gruppen2048.Binary.Third.Support
