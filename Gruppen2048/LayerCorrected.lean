module

public import Gruppen2048.LayerRebase

/-! Der mit z · Elternfaktor korrigierte Rest hat verschwindende
mittlere Invarianten. Sein oberer Anteil realisiert die Restscherung. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third Third.Layers

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r) (x : Lower r)
    {a : Vec d →ₗ[F] Vec e} {b : Vec e →ₗ[F] Vec h} {z : Vec h →ₗ[F] Vec k}
    {w : Twist A.s → Vec h} {c : Twist A.s → Twist A.s → Vec k}
    {i : o.GroupAt x ≃* o.GroupAt x}
    (hi : Above (parent A (o.g+x.val.1)) (parent A (o.g+x.val.1)) i (midMove A.s a) w)
    (hb : ∀ v, w (firstFactor A.s v) = b v)
    (hc : ∀ u v, carrierInc r.T (c u v) =
      Above.residue r.T (first A.s) r.C (o.cap x) (o.cap x) (midMove A.s a) w u v)

noncomputable def corrected (z : Vec h →ₗ[F] Vec k) (c : Twist A.s → Twist A.s → Vec k)
    (u v : Twist A.s) := c u v + z ((parent A (o.g+x.val.1)).factor u v)

include hi hb hc in
theorem correctable (hu : (a,b,z) ∈ LinearMap.ker (shearMatrix r)) :
    ∃ p : Pair d → Vec k, Exact (fun u v => o.corrected x z c u v - bil p u.2 v.2) := by
  have hn := hi.residue_central (o.cap_law x) (o.cap_law x) (fun _ => rfl) (fun _ _ => rfl) hc
  have ht : IsTri (0 : Cubic d k) := by constructor <;> intros <;> simp
  have h0 : MidInput A.s (0 : Cubic d k) 0 0 0 := by
    refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,fun x y z => ?_,fun _ => rfl,fun x y => ?_⟩
    · simp [diff,multi]
    · simp
  have hu' := LinearMap.mem_ker.mp hu
  have hs : MidInput A.s (0 : Cubic d k) 0 0 (o.corrected x z c) := by
    let D := parent A (o.g+x.val.1)
    refine ⟨⟨fun u => by rw [corrected,hn.left,D.norm_factor.left,map_zero,zero_add],
      fun u => by rw [corrected,hn.right,D.norm_factor.right,map_zero,zero_add]⟩,?_,?_,?_⟩
    · intro u v t
      have hh := congrArg z (D.factor_assoc u v t)
      simp only [diff,map_add,map_sub,map_zero] at hh
      change diff (o.corrected x z c) u v t = (0 : Vec k)
      rw [diff,corrected,corrected,corrected,corrected,add_add_add_comm,hn.assoc]
      exact Eq.trans (by abel) hh
    · intro v
      have hh : r.T (b v) + z (A.S v) = 0 := congrArg (fun y : X d e h k => y.2.1 v) hu'
      change o.corrected x z c (firstFactor A.s v) (firstFactor A.s v) = 0
      rw [corrected,o.read_sq x x a b hb hc hi.zero,parent_square,sub_self,zero_sub,
        neg_eq_of_add_eq_zero_left (twice _),hh]
    · intro u v
      have hh : r.D (a u.2) v + r.C u.2 (b v) + z (A.B u.2 v) = 0 :=
        congrArg (fun y : X d e h k => y.2.2 u.2 v) hu'
      change o.corrected x z c u (firstFactor A.s v) -
        o.corrected x z c (firstFactor A.s v) u = 0
      rw [corrected,corrected,add_sub_add_comm,← map_sub,parent_skew,
        o.read_skew x x a b hb hc,sub_self,sub_sub,zero_sub,
        neg_eq_of_add_eq_zero_left (twice _),hh]
  simpa only [topAdd,Pi.zero_apply,zero_add] using mid_unique ht hs h0

include hi hb hc in
theorem recover_offset (z : Vec h →ₗ[F] Vec k) (p : Pair d → Vec k)
    (hp : Exact (fun u v => o.corrected x z c u v - bil p u.2 v.2)) :
    o.Offset x a b p := by
  obtain ⟨c',l,hc',hl⟩ := hi.gap_pull (o.cap_law x) (o.cap_law x) (fun _ => rfl)
  have he : c' = c := funext fun u => funext fun v =>
    carrierInc_injective r.T ((hc' u v).trans (hc u v).symm)
  subst c'
  have hn := hi.residue_normal (o.cap_law x) (o.cap_law x) (fun _ _ => rfl) hc
  have hm : Normal (fun u v => c u v - bil p u.2 v.2) := by
    have hz : (1 : Twist A.s).2 = 0 := rfl
    exact ⟨fun u => by simp [hn.left,hz,bil],fun u => by simp [hn.right,hz,bil]⟩
  refine ⟨i,⟨w,hi,hb⟩,?_⟩
  rw [o.cap_eq]
  apply (adjust_shift (b := l) (c := fun u v => _ - _) hl
    (fun u v => bil p u.val.1 v.val.1)).mpr
  apply (exact_inflation (parent A (o.g+x.val.1)) hm).mpr
  refine ⟨z,?_⟩
  convert hp using 1
  funext u v
  rw [corrected]
  abel

#print axioms correctable
#print axioms recover_offset

end Gruppen2048.Binary.Fourth.Layer.Start
