module

public import Gruppen2048.LayerFrame
public import Gruppen2048.LayerAscent

/-! Der gemeinsame Parameter g über der Gruppe H der Klasse zwei.
Die vierte Schicht wird genau durch ein einziges Faktorensystem mit
Werten im abelschen Kern mit Quadratabbildung T beschrieben. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers Third.Layers.Model FactorModel

variable {d e h k : ℕ}

def first (s : Family d e) (x : Twist s) : Vec d := x.2

noncomputable def parent (A : Datum d e h) (g : Pair d → Vec h) :
    Chart (Layers.Model (A.law g)) (Twist A.s) h where
  π := down _ (A.over g)
  j := lastElt _
  s x := of _ (x.2,carrierPair A.S x.1 0)
  z x := carrierFibre x.val.2
  add := last_add _
  comm z x := (last_comm _ z x).symm
  zero := by rw [lastElt,map_zero,kernel_zero]
  one := rfl
  ker _ := rfl
  sec _ := rfl
  coord z x := by
    rw [lastElt,kernel_times]
    change carrierFibre (carrierPair A.S 0 z + x.val.2) = _
    rw [carrierFibre_add,carrierBase_pair,carrierTwist_zero_left,add_zero,carrierFibre_pair]
  norm _ := rfl
  split x := by
    apply val_injective
    rw [lastElt,kernel_times]
    change (x.val.1,carrierPair A.S 0 (carrierFibre x.val.2) +
      carrierPair A.S (carrierBase x.val.2) 0) = x.val
    rw [carrierPair_add,zero_add,add_zero]
    simp only [Pi.zero_apply,zero_mul,show (fun _ : Fin e => (0 : F)) = 0 from rfl,
      map_zero,add_zero,carrierPair_eta]

variable {A : Datum d e h} (r : Next A k) (g : Pair d → Vec h)

def Fits : Prop :=
  ∃ f : Factors (A,g) k, read (⟨(A,g),f⟩ : Fourth.Label d e h k) = r

abbrev System (t : Twist A.s → Twist A.s → Third.Carrier r.T) :=
  (parent A g).Output (first A.s) r.T r.C 0 t

theorem full_of_maps {f : Layers.Model (A.law g) → Layers.Model (A.law g) → V k}
    (ht : ∀ z, r.T z = (square f z).toAdd)
    (hc : ∀ (x : Layers.Model (A.law g)) z, r.C x.val.1 z = (bracket f z x).toAdd) :
    FullTop f := by
  let R := Subgroup.closure (values f)
  let M : AddSubgroup (Vec k) := {
    carrier := {z | Multiplicative.ofAdd z ∈ R}
    zero_mem' := R.one_mem
    add_mem' := fun hx hy => R.mul_mem hx hy
    neg_mem' := fun hx => R.inv_mem hx }
  have le : AddSubgroup.closure (Set.range r.T ∪ {v | ∃ x z, r.C x z = v}) ≤ M := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ (⟨z,rfl⟩ | ⟨x,z,rfl⟩)
    · rw [ht]
      exact Subgroup.subset_closure (k := values f) (Or.inl ⟨z,rfl⟩)
    · let y := Third.Layers.Model.lift (A.law g) x
      rw [show r.C x z = _ from hc y z]
      exact Subgroup.subset_closure (k := values f) (Or.inr ⟨z,y,rfl⟩)
  rw [show AddSubgroup.closure _ = ⊤ from r.full] at le
  exact top_unique fun z _ => le (AddSubgroup.mem_top z.toAdd)

theorem fits_iff_input : Fits r g ↔
    ∃ c, (parent A g).Input (first A.s) r.T r.C 0 c := by
  constructor
  · rintro ⟨f,rfl⟩
    let p : Fourth.Label d e h k := ⟨(A,g),f⟩
    have hc := of_normalized f.property.1
    refine ⟨fun x y => (f.val x y).toAdd,⟨⟨hc.left,hc.right⟩,fun x y z => ?_,fun z => ((read_spec p).1 z).symm,?_⟩⟩
    · change diff (fun x y => (f.val x y).toAdd) x y z = (0 : Vec k)
      rw [diff,sub_eq_zero,sub_eq_iff_eq_add]
      exact hc.assoc x y z
    · intro x z
      change (f.val x (lastElt _ z)).toAdd - (f.val (lastElt _ z) x).toAdd =
        (read p).C x.val.1 z
      rw [(read_spec p).2.1,bracket]
      change _ = (f.val _ _).toAdd - (f.val _ _).toAdd
      rw [sub_eq_add_neg,sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _),
        neg_eq_of_add_eq_zero_left (twice _),add_comm]
  · rintro ⟨c,hc⟩
    let f (x y) := Multiplicative.ofAdd (c x y)
    have hf : IsNormalizedCocycle f := by
      exact ⟨fun x => congrArg Multiplicative.ofAdd (hc.left x),
        fun x => congrArg Multiplicative.ofAdd (hc.right x),
        fun x y z => congrArg Multiplicative.ofAdd (hc.assoc x y z rfl)⟩
    have ht (z) : r.T z = (square f z).toAdd := (hc.sq z).symm
    have hb (x : Layers.Model (A.law g)) (z) : r.C x.val.1 z = (bracket f z x).toAdd := by
      change r.C (first A.s ((parent A g).π x)) z =
        c ((parent A g).j z) x - c x ((parent A g).j z)
      rw [← hc.skew,sub_eq_add_neg,sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _),
        neg_eq_of_add_eq_zero_left (twice _),add_comm]
    let p : Fourth.Label d e h k := ⟨(A,g),⟨f,hf,full_of_maps r g ht hb⟩⟩
    refine ⟨p.2,next_ext (r := read p) (s := r) ?_ ?_⟩
    · exact LinearMap.ext fun z => ((read_spec p).1 z).trans (ht z).symm
    · apply LinearMap.ext
      intro v
      exact LinearMap.ext fun z =>
        ((read_spec p).2.1 (Third.Layers.Model.lift _ v) z).trans
          (hb (Third.Layers.Model.lift _ v) z).symm

theorem fits_iff_system : Fits r g ↔ ∃ t, System r g t := by
  rw [fits_iff_input]
  exact Chart.reduces _ _ _ (fun _ _ => rfl) rfl ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

end Gruppen2048.Binary.Fourth.Layer
