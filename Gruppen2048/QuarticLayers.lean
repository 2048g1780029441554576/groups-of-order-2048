module

public import Gruppen2048.QuarticEquations
public import Gruppen2048.CubicLineKey
public import Gruppen2048.CubicDual

/-! The two possible types of the third layer when the last two dimensions
are one. In the cyclic case the distinguished row of the square map is
a line tensor. In the other case the row space contains a product space. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third Third.Layers FactorModel

variable {d e h k : ℕ}

theorem top_full {M : Type} [AddCommGroup M] {L : Layers M e h} {B : ActionData d e h}
    {t : Vec d → Vec d → M} {u : L.Law B t}
    {f : Layers.Model u → Layers.Model u → V k} (ht : FullTop f)
    {T : Vec h →ₗ[F] Vec k} {C : ActionData d h k}
    (hT : ∀ z, T z = (square f z).toAdd)
    (hC : ∀ (x : Layers.Model u) z, C x.val.1 z = (bracket f z x).toAdd) : Full T C := by
  let R := AddSubgroup.closure (Set.range T ∪ {v | ∃ x z, C x z = v} : Set (Vec k))
  let S : Subgroup (V k) := {
    carrier := {x | x.toAdd ∈ R}
    one_mem' := R.zero_mem
    mul_mem' := fun hx hy => R.add_mem hx hy
    inv_mem' := fun hx => R.neg_mem hx }
  have le : Subgroup.closure (values f) ≤ S := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ (⟨z,rfl⟩ | ⟨z,x,rfl⟩)
    · exact AddSubgroup.subset_closure (k := Set.range T ∪ {v | ∃ x z, C x z = v})
        (Or.inl ⟨z,hT z⟩)
    · exact AddSubgroup.subset_closure (k := Set.range T ∪ {v | ∃ x z, C x z = v})
        (Or.inr ⟨x.val.1,z,hC x z⟩)
  rw [ht] at le
  exact top_unique fun v _ => le (Subgroup.mem_top (Multiplicative.ofAdd v))

structure Next (A : Datum d e h) (k : ℕ) where
  T : Vec h →ₗ[F] Vec k
  C : ActionData d h k
  D : ActionData e e k
  full : Full T C
  laws : Equations A.s A.S A.B T C D

def Reads (p : Fourth.Label d e h k) (r : Next p.1.1 k) : Prop :=
  (∀ z, r.T z = (square p.2.val z).toAdd) ∧
  (∀ (x : Third.Label.GroupOf p.1) z, r.C x.val.1 z = (bracket p.2.val z x).toAdd) ∧
  (∀ a b, r.D (p.1.1.kernel.proj a) (p.1.1.kernel.proj b) =
    (skew p.2.val (Model.kernelElt (p.1.1.law p.1.2) a)
      (Model.kernelElt (p.1.1.law p.1.2) b)).toAdd)

theorem Label.reads (p : Fourth.Label d e h k) : ∃ r, Reads p r := by
  have hf := p.2.property.1
  have hu := p.1.1.over p.1.2
  have hB := p.1.1.full
  obtain ⟨T,hT⟩ := square_linear hf hu hB
  obtain ⟨C,hC⟩ := bracket_linear hf hu hB
  obtain ⟨D,hD⟩ := internal_linear hf hu hB
  exact ⟨⟨T,C,D,top_full p.2.property.2 hT hC,equations hf hu hB hT hC hD⟩,hT,hC,hD⟩

namespace Next

variable {A : Datum d e 1} (r : Next A 1)

def character := leg r.C (fromField 1)

theorem scalar (v : Vec d) (z : Vec 1) : r.C v z = r.character v • z := by
  have hz : z = toField z • fromField 1 := by
    apply toField_inj
    rw [map_smul,toField_from,smul_eq_mul,mul_one]
  rw [hz,map_smul,smul_comm (r.character v)]
  apply toField_inj
  rw [map_smul,map_smul,map_smul,toField_from,smul_eq_mul (r.character v),mul_one]
  rfl

theorem dichotomy : r.T = LinearMap.id ∨ r.T = 0 := by
  have ht (z : Vec 1) : z = 0 ∨ z = fromField 1 :=
    supportNonzero_vec_one (fromField 1) z (by
      intro he
      have hh := congrArg (fun x => toField x) he
      simp only [toField_from,map_zero] at hh
      exact one_ne_zero hh)
  rcases ht (r.T (fromField 1)) with ht0 | ht1
  · right
    apply LinearMap.ext
    intro z
    rcases ht z with rfl | rfl
    · exact map_zero _
    · exact ht0
  · left
    apply LinearMap.ext
    intro z
    rcases ht z with rfl | rfl
    · exact map_zero _
    · exact ht1

theorem cyclic_action (ht : r.T = LinearMap.id) (v : Vec d) (w : Vec e) :
    A.B v w = r.character v • A.S w := by
  have h := r.laws.first v w
  rw [ht,LinearMap.id_apply,r.scalar] at h
  exact h.symm

theorem cyclic_abelian (ht : r.T = LinearMap.id) : r.D = 0 := by
  apply tensor_quad_ext A.s
  intro v
  apply LinearMap.ext
  intro w
  rw [r.laws.second,ht,LinearMap.id_apply,r.scalar,r.cyclic_action ht]
  rcases scalar_cases (r.character v) with hh | hh
  · simp [hh]
  · simp [hh,twice]

theorem cyclic_line (ht : r.T = LinearMap.id) :
    ∃ b : Covec d, b ≠ 0 ∧ b ≠ r.character ∧
      tensorFn A.s A.S A.B = lineTensor r.character b ∧
      lineForm r.character b ∈ middleSpace A.s := by
  have hq := (tensor_in_iff _ _).mp (tensor_inside A.s A.S A.B)
  have hl (x : Vec d) : (tensorFn A.s A.S A.B x).1 = (tensorFn A.s A.S A.B x).2 • r.character := by
    apply LinearMap.ext
    intro y
    change toField (A.B y (quad A.s x)) = toField (A.S (quad A.s x)) * r.character y
    rw [r.cyclic_action ht,map_smul,smul_eq_mul,mul_comm]
  obtain ⟨b,hb⟩ := tensorLaw_line r.character _ A.tensor_law hq.1 hl
  have hn : tensorSpan (lineTensor r.character b) ≠ ⊥ := by
    rw [← hb,tensor_span]
    exact A.support_nonzero
  obtain ⟨a,ha⟩ := LineKey.of_line (P := 1) hn (by rw [lineTensor_move]; rfl)
  have he := ((lineTensor_eq _ _ _ _ a.nz a.ne).mp ha).1
  have hs : tensorFn A.s A.S A.B = lineTensor r.character a.b := by
    rw [hb]
    exact ha.symm.trans (congrArg (fun l => lineTensor l a.b) he)
  refine ⟨a.b,a.nz,he ▸ a.ne,hs,hq.2 ?_⟩
  rw [hs]
  exact lineForm_mem_rows _ _

theorem flat_character (ht : r.T = 0) : r.character ≠ 0 := by
  intro hn
  apply (full_iff_support _ _).mp r.full
  refine (supportMap_range_eq_bot _ _).mpr ⟨fun z => by rw [ht]; rfl,fun x z => ?_⟩
  rw [r.scalar,hn,LinearMap.zero_apply,zero_smul]

theorem flat_square (ht : r.T = 0) : A.S = 0 := by
  obtain ⟨v,hv⟩ := Function.ne_iff.mp (show (r.character : Vec d → F) ≠ 0 from
    fun h => r.flat_character ht (LinearMap.ext (congrFun h)))
  have hone := (scalar_cases (r.character v)).resolve_left hv
  apply LinearMap.ext
  intro w
  have he := r.laws.first v w
  rw [ht,LinearMap.zero_apply,r.scalar,hone,one_smul] at he
  exact he

theorem flat_quad (ht : r.T = 0) (v : Vec d) :
    r.D (quad A.s v) = r.character v • A.B v := by
  apply LinearMap.ext
  intro w
  rw [r.laws.second,ht,LinearMap.zero_apply,zero_add,r.scalar,LinearMap.smul_apply]

theorem flat_range (ht : r.T = 0) (v : Vec d) : A.B v ∈ LinearMap.range r.D := by
  have key (x : Vec d) (hx : r.character x = 1) : A.B x ∈ LinearMap.range r.D :=
    ⟨quad A.s x,by rw [r.flat_quad ht,hx,one_smul]⟩
  rcases scalar_cases (r.character v) with hv | hv
  · obtain ⟨x,hx⟩ := Function.ne_iff.mp (show (r.character : Vec d → F) ≠ 0 from
      fun h => r.flat_character ht (LinearMap.ext (congrFun h)))
    have hx1 := (scalar_cases (r.character x)).resolve_left hx
    have hh := (LinearMap.range r.D).sub_mem (key (v+x) (by rw [map_add,hv,hx1,zero_add]))
      (key x hx1)
    rwa [map_add,add_sub_cancel_right] at hh
  · exact key v hv

theorem flat_factor (ht : r.T = 0) :
    ∃ p : Vec d →ₗ[F] Vec e, (∀ v, A.B v = r.D (p v)) ∧
      ∀ v, quad A.s v - r.character v • p v ∈ LinearMap.ker r.D := by
  obtain ⟨j,hj⟩ := dual_pseudoinverse r.D
  let p := j.comp A.B
  have hp (v : Vec d) : A.B v = r.D (p v) := by
    obtain ⟨w,hw⟩ := r.flat_range ht v
    rw [show p v = j (A.B v) from rfl,← hw,hj]
  refine ⟨p,hp,fun v => ?_⟩
  rw [LinearMap.mem_ker,map_sub,map_smul,r.flat_quad ht,hp,sub_self]

theorem flat_nonzero (ht : r.T = 0) : r.D ≠ 0 := by
  intro hz
  obtain ⟨p,hp,_⟩ := r.flat_factor ht
  apply A.support_nonzero
  refine (supportMap_range_eq_bot _ _).mpr ⟨fun w => by rw [r.flat_square ht]; rfl,?_⟩
  intro x w
  rw [hp,hz]; rfl

end Next

end Gruppen2048.Binary.Fourth
