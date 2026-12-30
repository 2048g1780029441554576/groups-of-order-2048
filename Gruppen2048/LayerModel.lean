module

public import Gruppen2048.LayerSlice
public import Gruppen2048.LayerCount

/-! Koordinaten über einem beliebigen gelösten Ausgangspunkt.
Die Parameter sind der Kern der gemeinsamen linearen Gleichung und die
freien quadratischen Spalten. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers FactorModel

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} {g : Pair d → Vec h}

def additive (f : Factors (A,g) k) (x y : Layers.Model (A.law g)) := (f.val x y).toAdd

abbrev TopInput (r : Next A k) (g : Pair d → Vec h)
    (c : Layers.Model (A.law g) → Layers.Model (A.law g) → Vec k) :=
  (parent A g).Input (first A.s) r.T r.C 0 c

theorem input_of_read (f : Factors (A,g) k)
    (hr : read (⟨(A,g),f⟩ : Fourth.Label d e h k) = r) : TopInput r g (additive f) := by
  subst r
  let p : Fourth.Label d e h k := ⟨(A,g),f⟩
  have hc := of_normalized f.property.1
  refine ⟨⟨hc.left,hc.right⟩,fun x y z => ?_,fun z => ((read_spec p).1 z).symm,?_⟩
  · change diff (additive f) x y z = (0 : Vec k)
    rw [diff,sub_eq_zero,sub_eq_iff_eq_add]
    exact hc.assoc x y z
  · intro x z
    change (f.val x (Layers.Model.lastElt _ z)).toAdd - (f.val (Layers.Model.lastElt _ z) x).toAdd =
      (read p).C x.val.1 z
    rw [(read_spec p).2.1,bracket]
    change _ = (f.val _ _).toAdd - (f.val _ _).toAdd
    rw [sub_eq_add_neg,sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _),
      neg_eq_of_add_eq_zero_left (twice _),add_comm]

theorem make_factor {c : Layers.Model (A.law g) → Layers.Model (A.law g) → Vec k}
    (hc : TopInput r g c) :
    ∃ f : Factors (A,g) k, read (⟨(A,g),f⟩ : Fourth.Label d e h k) = r ∧ additive f = c := by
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
  refine ⟨p.2,next_ext (r := read p) (s := r) ?_ ?_,rfl⟩
  · exact LinearMap.ext fun z => ((read_spec p).1 z).trans (ht z).symm
  · apply LinearMap.ext
    intro v
    exact LinearMap.ext fun z =>
      ((read_spec p).2.1 (Layers.Model.lift _ v) z).trans (hb (Layers.Model.lift _ v) z).symm

structure Start (r : Next A k) where
  g : Pair d → Vec h
  t : Twist A.s → Twist A.s → Third.Carrier r.T
  law : System r g t

abbrev Data (r : Next A k) := ↥(LinearMap.ker (equations r)) × (Pair d → Vec k)

theorem start_iff (r : Next A k) : Nonempty (Start r) ↔ ∃ g, Fits r g := by
  constructor
  · rintro ⟨o⟩
    exact ⟨o.g,(fits_iff_system r _).mpr ⟨o.t,o.law⟩⟩
  · rintro ⟨g,hg⟩
    obtain ⟨t,ht⟩ := (fits_iff_system r _).mp hg
    exact ⟨⟨g,t,ht⟩⟩

namespace Start

variable (o : Start r) (x : Data r)

noncomputable def piece (r : Next A k) (x : Data r) :=
  topAdd (unpackMid A.s x.1.val.2.1 x.1.val.2.2
    (origin A.s (phi r.T r.C x.1.val.1) _ _ (phi_tri _ _ _)
      ((mem_equations _ _).mp x.1.property))) x.2

theorem piece_law : Inflated A.s (phi r.T r.C x.1.val.1) (piece r x) := by
  have hb := (mem_equations r _).mp x.1.property
  have hi := (origin_mid (phi_tri _ _ _) hb).packed (fun _ _ => rfl) rfl
  exact inflated_add ⟨hi.toNormal,hi.law⟩ _

noncomputable def cocycle :=
  (parent A (o.g+x.1.val.1)).pack (first A.s) r.T r.C (vary r o.t x.1.val.1 (piece r x))

theorem valid : TopInput r (o.g+x.1.val.1) (o.cocycle x) :=
  ((vary_iff o.law _ _).mpr (piece_law x)).packed (fun _ _ => rfl) rfl

noncomputable def raw : Raw (⟨A,r⟩ : Frame d e h k) :=
  ⟨⟨(A,o.g+x.1.val.1),(make_factor (o.valid x)).choose⟩,
    congrArg (Sigma.mk A (β := fun a => Next a k)) (make_factor (o.valid x)).choose_spec.1⟩

theorem raw_eq : additive (A := A) (g := o.g+x.1.val.1) (o.raw x).val.2 = o.cocycle x :=
  (make_factor (o.valid x)).choose_spec.2

noncomputable def classOf : Fibre (⟨A,r⟩ : Frame d e h k) := point (o.raw x)

theorem top_add (p : Pair d → Vec k) (u v : Layers.Model (A.law (o.g+x.1.val.1))) :
    o.cocycle (x.1,p) u v = o.cocycle (x.1,0) u v + bil p u.val.1 v.val.1 := by
  let w := o.g+x.1.val.1
  have he : vary r o.t x.1.val.1 (piece r (x.1,p)) =
      fun a b => vary r o.t x.1.val.1 (piece r (x.1,0)) a b + carrierInc r.T (bil p a.2 b.2) := by
    funext a b
    simp [vary,piece,topAdd,bil,map_add,add_assoc]
  change (parent A w).pack _ _ _ (vary r o.t x.1.val.1 (piece r (x.1,p))) u v = _
  rw [he]
  exact Chart.pack_add (parent A w) (first A.s) r.T r.C (vary r o.t x.1.val.1 (piece r (x.1,0)))
    (fun a b => bil p a.2 b.2) u v

end Start
end Gruppen2048.Binary.Fourth.Layer
