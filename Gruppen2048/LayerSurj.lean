module

public import Gruppen2048.LayerModel

/-! Vollständigkeit der kleinen Parameter. Jeder Punkt der markierten
Faser wird getroffen, sogar mit fest vorgegebenem g auf der dritten
Schicht. Für die Vollständigkeit genügen reine Schnittwechsel. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} {g : Pair d → Vec h}

theorem exact_step {f f' : Factors (A,g) k}
    (he : Exact (fun x y => additive f x y - additive f' x y)) :
    Step (⟨(A,g),f⟩ : Fourth.Label d e h k) ⟨(A,g),f'⟩ 1 := by
  obtain ⟨b,hb⟩ := (exact_difference (f := f.val) (g := f'.val) (MulEquiv.refl _)
    (MulEquiv.refl _)).mp he
  exact (step_iff_cochain _ _ _).mpr ⟨MulEquiv.refl _,MulEquiv.refl _,b,fun _ => rfl,hb⟩

theorem raw_cases (a : Raw (⟨A,r⟩ : Frame d e h k)) :
    ∃ (g : Pair d → Vec h) (f : Factors (A,g) k),
      a.val = ⟨(A,g),f⟩ ∧ read (⟨(A,g),f⟩ : Fourth.Label d e h k) = r := by
  rcases a with ⟨⟨⟨D,g⟩,f⟩,ha⟩
  have he : D = A := congrArg Sigma.fst ha
  subst D
  exact ⟨g,f,rfl,eq_of_heq (Sigma.mk.inj ha).2⟩

theorem fibre_nonempty (r : Next A k) :
    Nonempty (Fibre (⟨A,r⟩ : Frame d e h k)) ↔ Nonempty (Start r) := by
  rw [start_iff]
  constructor
  · rintro ⟨x⟩
    obtain ⟨g,f,_,hf⟩ := raw_cases x.out
    exact ⟨g,f,hf⟩
  · rintro ⟨g,f,hf⟩
    exact ⟨point ⟨⟨(A,g),f⟩,congrArg (Sigma.mk A (β := fun a => Next a k)) hf⟩⟩

namespace Start

variable (o : Start r)

theorem pack_vary (a : Pair d → Vec h) (b : Twist A.s → Twist A.s → Vec k)
    (x y : Layers.Model (A.law (o.g+a))) :
    (parent A (o.g+a)).pack (first A.s) r.T r.C (vary r o.t a b) x y =
      (parent A (o.g+a)).pack (first A.s) r.T r.C
        (fun u v => o.t u v + liftG r.T a u.2 v.2) x y +
        b ((parent A (o.g+a)).π x) ((parent A (o.g+a)).π y) :=
  Chart.pack_add _ _ _ _ (fun u v : Twist A.s => o.t u v + liftG r.T a u.2 v.2) b x y

theorem covers (a : Pair d → Vec h) (f : Factors (A,o.g+a) k)
    (hf : read (⟨(A,o.g+a),f⟩ : Fourth.Label d e h k) = r) :
    ∃ x : Data r, Step (⟨(A,o.g+a),f⟩ : Fourth.Label d e h k) (o.raw x).val 1 := by
  have hi := input_of_read f hf
  obtain ⟨t,ht,he⟩ := hi.packed ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    (fun _ _ => rfl) rfl
  obtain ⟨b,rfl⟩ := vary_all o.law a ht
  obtain ⟨S,B,hb,p,hp⟩ := slice_all ((vary_iff o.law a b).mp ht) (phi_tri _ _ _)
  let x : Data r := (⟨(a,S,B),(mem_equations _ _).mpr hb⟩,p)
  refine ⟨x,exact_step (A := A) (g := o.g+a) (f := f) (f' := (o.raw x).val.2) ?_⟩
  rw [o.raw_eq x]
  refine exact_chain he ?_
  have hq : Exact (fun u v => b u v - piece r x u v) := hp
  have h := exact_pull (parent A (o.g+a)).π hq
  convert h using 1
  funext u v
  change (parent A (o.g+a)).pack _ _ _ (vary r o.t a b) u v -
    (parent A (o.g+a)).pack _ _ _ (vary r o.t a (piece r x)) u v = _
  rw [o.pack_vary,o.pack_vary,add_sub_add_left_eq_sub]

theorem class_onto : Function.Surjective o.classOf := by
  intro t
  obtain ⟨a,rfl⟩ := Quotient.exists_rep t
  obtain ⟨g,f,hf,hr⟩ := raw_cases a
  obtain ⟨b,rfl⟩ : ∃ b, g = o.g + b := ⟨g-o.g,(add_sub_cancel _ _).symm⟩
  obtain ⟨x,hx⟩ := o.covers b f hr
  refine ⟨x,Eq.symm ((point_eq a (o.raw x)).mpr ?_)⟩
  rw [hf]
  exact hx

theorem fixed_iff (x : Data r) (P : stab (⟨A,r⟩ : Frame d e h k)) :
    o.classOf x ∈ MulAction.fixedBy _ P ↔ Step (o.raw x).val (o.raw x).val P.val :=
  smul_iff P _ _

theorem iso_iff_orbit (x y : Data r) :
    Nonempty (Fourth.Label.GroupOf (o.raw x).val ≃* Fourth.Label.GroupOf (o.raw y).val) ↔
      orbit (o.raw x) = orbit (o.raw y) := (orbit_eq _ _).symm

end Start

#print axioms fibre_nonempty
#print axioms Start.class_onto
#print axioms Start.fixed_iff
#print axioms Start.iso_iff_orbit

end Gruppen2048.Binary.Fourth.Layer
