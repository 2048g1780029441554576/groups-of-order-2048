module
public import Gruppen2048.FlatVLaw
public import Gruppen2048.FlatVKernel

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {G D : Type} [Group G] [Group D] {i : Index}

structure Images (G : Type) where
  B : G
  Z : G
  H : G

def view (j : i.N →* G) : Images G := ⟨j i.b,j i.Z,j i.H⟩

namespace Images
variable (s : Images G)

def T := ⁅s.B,s.Z⁆
def read (k : i.N) := readK s.B s.T s.Z k.low * if k.flag then s.H else 1

structure Law (s : Images G) (i : Index) : Prop where
  body : (tbl i.old).Laws s.B s.T s.Z
  square : s.H*s.H = if i.eps then s.B^4 else 1
  swap : s.H*s.B = (if i.rho then s.B^4 else 1) * s.B * s.H
  stay : s.H*s.Z = s.Z*s.H

theorem maps_v (l : I) (j : K l →* G) : j v = j w ^ 4 := by
  rw [← last_bit,map_pow]

def Law.hom {s : Images G} (h : s.Law i) : i.N →* G := by
  let j := readHom h.body
  have hw : j w = s.B := read_b _
  have hz : j z = s.Z := read_z _
  refine i.step.extend j s.H ?_ ?_
  · change s.H*s.H = j (if i.eps then v else 1)
    rw [apply_ite j,maps_v,hw,map_one,h.square]
  intro k
  have he : (MulAut.conj s.H).toMonoidHom.comp j = j.comp i.step.α := by
    apply detect
    · change s.H*j w*s.H⁻¹ = j (tau i.rho w)
      rw [(tau_terms _ _).2.2.2.1,map_mul,apply_ite j,maps_v,hw,map_one,h.swap,mul_inv_cancel_right]
    change s.H*j z*s.H⁻¹ = j (tau i.rho z)
    rw [(tau_terms _ _).2.2.1,hz,h.stay,mul_inv_cancel_right]
  exact mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun he k)

@[simp] theorem Law.hom_view {s : Images G} (h : s.Law i) : view h.hom = s := by
  simp only [view,Index.b,Index.Z,Index.H,Law.hom,Step.extend_inc,Step.extend_top,read_b,read_z]

theorem Law.hom_apply {s : Images G} (h : s.Law i) (x : i.N) : h.hom x = s.read x := rfl

theorem identity_laws (l : I) : (tbl l).Laws (w : K l) r z := by
  have hl : ∀ l, (w : K l)^(tbl l).m = 1 ∧ (r : K l)^4 = 1 ∧
      (r : K l)*w = w*w^(4*(tbl l).κ)*r ∧ (w : K l)^(4*(tbl l).κ)*r = r*w^(4*(tbl l).κ) ∧
      (z : K l)*w*z⁻¹ = r^3*w ∧
      (z : K l)*r*z⁻¹ = r^3*w^2*(r^2)^(tbl l).γ*(w^4)^(tbl l).η ∧
      (z : K l)^4 = Table.eval w r (tbl l).last := by decide +kernel
  obtain ⟨a,b,c,d,e,f,g⟩ := hl l
  exact ⟨a,b,c,d,e,f,g⟩

theorem view_T (j : i.N →* G) : (view j).T = j i.t := by
  rw [Index.t,r_eq,map_commutatorElement,map_commutatorElement];rfl

theorem view_law (j : i.N →* G) : (view j).Law i := by
  let f := j.comp i.step.inc
  have hb : (view j).B = f w := rfl
  have ht : (view j).T = f r := view_T j
  have hz : (view j).Z = f z := rfl
  obtain ⟨a,b,c,d,e,g,k⟩ := identity_laws i.old
  constructor
  · rw [hb,ht,hz]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [← map_pow,a,map_one]
    · rw [← map_pow,b,map_one]
    · simp only [← map_pow,← map_mul,c]
    · rw [← map_pow];exact d.map f
    · simp only [← map_pow,← map_inv,← map_mul,e]
    · simp only [← map_pow,← map_inv,← map_mul,g]
    · rw [← map_pow,k,Table.eval,Table.eval,map_mul,map_pow,map_pow]
  · change j i.step.top * j i.step.top = _
    rw [← map_mul,i.step.square,hb]
    change f (if i.eps then v else 1) = _
    rw [apply_ite f,maps_v,map_one]
  · change j i.step.top * j (i.step.inc w) = _
    rw [← map_mul,i.step.push,map_mul,hb]
    change f (tau i.rho w) * j i.step.top = _
    rw [(tau_terms _ _).2.2.2.1,map_mul,apply_ite f,maps_v,map_one];rfl
  change j i.step.top * j (i.step.inc z) = _
  rw [← map_mul,i.step.push,map_mul,hz]
  change f (tau i.rho z) * j i.step.top = _
  rw [(tau_terms _ _).2.2.1];rfl

theorem determine {f g : i.N →* G} (hb : f i.b = g i.b) (hz : f i.Z = g i.Z)
    (hh : f i.H = g i.H) : f = g := by
  exact i.step.detect (fun x => DFunLike.congr_fun
    (detect (f:=f.comp i.step.inc) (g:=g.comp i.step.inc) hb hz) x) hh

theorem eval (j : i.N →* G) (x : i.N) : (view j).read x = j x := by
  have h := view_law j
  have he : h.hom = j := determine (congrArg B h.hom_view) (congrArg Z h.hom_view)
    (congrArg H h.hom_view)
  exact DFunLike.congr_fun he x

end Images
end Gruppen2048.Flat.V
