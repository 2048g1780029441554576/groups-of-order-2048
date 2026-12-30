module

public import Gruppen2048.LayerOrbChanges
public import Gruppen2048.LayerOrbOrders

/-! Bestimme die nächste Matrix spaltenweise aus den Bildern von
Erzeugern. Derselbe Test gilt für (S,B) wie für (T,C). -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Pairing

variable {d e h k : ℕ}

abbrev End (n : ℕ) := Vec n →ₗ[F] Vec n
abbrev Inputs (h : ℕ) := Fin h → List (ℕ × ℕ × ℕ)

structure Ops (d e h : ℕ) where
  S : Vec e →ₗ[F] Vec h
  B : ActionData d e h
  full : Full S B

def low (A : Datum d e h) : Ops d e h := ⟨A.S,A.B,A.full⟩
def high (b : Frame d e h k) : Ops d h k := ⟨b.2.T,b.2.C,b.2.full⟩

namespace Ops

variable (a b : Ops d e h) (P : End d) (Q : End e) (Z : End h)

/-- Eine endliche Summe von Erzeugern. Die Tupel sind (w,x,v)
für den Summanden S w + B x v. -/
def eval (ts : List (ℕ × ℕ × ℕ)) : Vec h :=
  (ts.map fun t => a.S (Q (unpack e t.1)) +
    a.B (P (unpack d t.2.1)) (Q (unpack e t.2.2))).sum

abbrev Basis (w : Inputs h) : Prop :=
  ∀ i j, a.eval LinearMap.id LinearMap.id (w i) j = unit i j

noncomputable def induced (w : Inputs h) : End h :=
  liftCombine (fun i => a.eval P Q (w i))

def Maps : Prop :=
  (∀ w, Z (a.S w) = b.S (Q w)) ∧ ∀ x w, Z (a.B x w) = b.B (P x) (Q w)

abbrev Check : Prop :=
  (∀ i j, Z (a.S (unit i)) j = b.S (Q (unit i)) j) ∧
  ∀ l i j, Z (a.B (unit l) (unit i)) j = b.B (P (unit l)) (Q (unit i)) j

theorem maps_iff : a.Maps b P Q Z ↔ a.Check b P Q Z := by
  constructor
  · intro hm
    exact ⟨fun i j => congrFun (hm.1 _) j,fun l i j => congrFun (hm.2 _ _) j⟩
  · rintro ⟨hs,hb⟩
    constructor
    · intro w
      rw [← vec_units w,map_sum,map_sum,map_sum,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,map_smul,map_smul,map_smul,funext (hs i)]
    · intro x w
      have hu (l : Fin d) : Z (a.B (unit l) w) = b.B (P (unit l)) (Q w) := by
        rw [← vec_units w,map_sum,map_sum,map_sum,map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul,map_smul,map_smul,map_smul,funext (hb l i)]
      rw [← vec_units x,map_sum,LinearMap.sum_apply,map_sum,map_sum,map_sum,LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,LinearMap.smul_apply,map_smul,map_smul,map_smul,LinearMap.smul_apply,hu]

variable {a b P Q Z}

theorem Maps.forced (m : a.Maps b P Q Z) {w : Inputs h} (hw : a.Basis w) :
    Z = b.induced P Q w := by
  apply lift_hom_ext
  intro i
  rw [induced,liftCombine_single,← Interval.unit_single_id,← funext (hw i)]
  simp only [eval,LinearMap.id_apply,map_list_sum,List.map_map,Function.comp_def,map_add,m.1,m.2]

theorem Maps.bijective (m : a.Maps b P Q Z)
    (hp : Function.Surjective P) (hq : Function.Surjective Q) : Function.Bijective Z := by
  have le : AddSubgroup.closure (Set.range b.S ∪ {z | ∃ x v, b.B x v = z}) ≤
      Z.toAddMonoidHom.range := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ (⟨w,rfl⟩ | ⟨x,v,rfl⟩)
    · obtain ⟨w,rfl⟩ := hq w
      exact ⟨_,m.1 w⟩
    · obtain ⟨x,rfl⟩ := hp x
      obtain ⟨v,rfl⟩ := hq v
      exact ⟨_,m.2 x v⟩
  rw [show AddSubgroup.closure _ = ⊤ from b.full] at le
  have hs : Function.Surjective Z := fun z => le (AddSubgroup.mem_top z)
  exact ⟨Finite.injective_iff_surjective.mpr hs,hs⟩

end Ops

#print axioms Ops.Maps.forced
#print axioms Ops.maps_iff
#print axioms Ops.Maps.bijective

end Gruppen2048.Binary.Fourth.Layer.Orb
