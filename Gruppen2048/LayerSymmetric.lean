module

public import Gruppen2048.LayerSeed

/-! Bei kommutativem H und symmetrischer Ausgangshebung ist der konstante
Anteil der Restbewegung symmetrisch. Dies bleibt beim Sektionswechsel wahr. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}
    (hm : ∀ u v : Twist A.s, u*v = v*u) (hc : r.C = 0)

include hm hc in
theorem Seed.comm (s : Seed r) (ht : ∀ u v, s.t u v = s.t v u) (u v : Twist A.s) :
    s.start.t u v = s.start.t v u := by
  obtain ⟨l,_,hl⟩ := s.normalized.choose_spec
  unfold Seed.start
  rw [hl,Seed.rewrite,Seed.rewrite,ht,hm u v,hc]
  simp only [LinearMap.zero_apply,map_zero,sub_zero]
  abel

include hm in
theorem exact_comm {f : HFun A (Vec k)} (hf : Exact f) (u v : Twist A.s) : f u v = f v u := by
  obtain ⟨l,hl⟩ := hf
  have he := (hl u v).trans (hl v u).symm
  simp only [adjust,hm u v] at he
  exact Eq.trans (by abel) (congrArg (fun z => z - l (v*u) + l u + l v) he) |>.trans (by abel)

namespace Start

variable (o : Start r) (ht : ∀ u v, o.t u v = o.t v u)

include hm hc ht in
theorem symmetric_origin (t : Rest r) :
    ∃ p, o.Offset 0 t.val.1 t.val.2.1 p ∧ ∀ x y, bil p x y = bil p y x := by
  obtain ⟨⟨a,b,z⟩,hu⟩ := t
  let y : Lower r := 0
  have he := (move_ker y _).mpr hu
  have hg : y.val.1 = y.val.1 + motionMap A.s A.S A.B (b,a) :=
    congrArg (fun u : Lower r => u.val.1) he
  have hh : o.g + y.val.1 = o.g + y.val.1 + motionMap A.s A.S A.B (b,a) := by
    rw [add_assoc]
    exact congrArg (o.g + ·) hg
  obtain ⟨i,w,hi,hw⟩ := prescribed a A b _ _ hh
  obtain ⟨c,_,hec,_⟩ := hi.gap_pull (o.cap_law y) (o.cap_law y) (fun _ => rfl)
  obtain ⟨p,hp⟩ := o.correctable y hi hw hec hu
  refine ⟨p,o.recover_offset y hi hw hec z p hp,fun x x' => ?_⟩
  let u : Twist A.s := (0,x)
  let v : Twist A.s := (0,x')
  have hf : (parent A o.g).factor u v = (parent A o.g).factor v u := by
    rw [← o.law.proj,← o.law.proj,ht]
  have h1 : o.corrected y z c u v - changeTerm y a z u v =
      o.corrected y z c v u - changeTerm y a z v u := by
    apply carrierInc_injective r.T
    rw [o.slope_law y z hec,o.slope_law y z hec,hf,Above.residue,Above.residue,hm u v,
      ht u v,ht (midMove A.s a u) (midMove A.s a v),hc]
    simp only [LinearMap.zero_apply,map_zero,sub_zero]
    abel
  have h2 := exact_comm hm hp u v
  have h3 := exact_comm hm (slope_spec y a z).2 u v
  simp only [show slope y a z = 0 from slope_zero _ _,show bil (0 : Pair d → Vec k) = 0 by
    funext x y; simp [bil],Pi.zero_apply,sub_zero] at h3
  rw [h3] at h1
  rw [sub_left_inj.mp h1] at h2
  exact sub_right_inj.mp h2

#print axioms symmetric_origin

end Start
end Gruppen2048.Binary.Fourth.Layer
