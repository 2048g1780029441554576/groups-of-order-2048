module
public import Gruppen2048.FlatVTriple
public import Gruppen2048.FlatVWhole

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

variable {N G : Type} [Group N] [Group G]

theorem stamp_of (j : N →* G) (hj : Function.Injective j) (x : G)
    (hc : ∀ a, x * j a * x⁻¹ ∈ j.range) (hs : x^2 ∈ j.range) :
    ∃ r : Step N, Stamp j x r := by
  obtain ⟨q,hq⟩ := hs
  rw [sq] at hq
  choose α h using hc
  have hp (a : N) : x * j a = j (α a) * x := (eq_mul_inv_iff_mul_eq.mp (h a)).symm
  let f : N →* N := {
    toFun := α
    map_one' := hj (by rw [h,map_one,mul_one,mul_inv_cancel])
    map_mul' := fun a b => hj (by rw [h,map_mul,map_mul,h,h];group) }
  have hf : f q = q := hj (by change j (α q) = _;rw [h,hq];group)
  have he (a : N) : f (f a)*q = q*a := by
    apply hj
    change j (α (α a)*q) = _
    rw [map_mul,map_mul,h,h,hq]
    group
  exact ⟨⟨f,q,hf,he⟩,hq.symm,hp⟩

theorem triple_of (j : N →* G) (hj : Function.Injective j)
    (hc : series G 1 ≤ j.range) (x y z : G) : ∃ t : Triple N, t.Fits j x y z := by
  have use (x : G) : ∃ r : Step N, Stamp j x r := by
    apply stamp_of j hj x _ (hc (Binary.sq_mem _))
    intro a
    have hh := j.range.mul_mem (hc (comm_mem x (j a))) (show j a ∈ j.range from ⟨a,rfl⟩)
    rwa [commutatorElement_def,inv_mul_cancel_right] at hh
  obtain ⟨r,hr⟩ := use x
  obtain ⟨s,hs⟩ := use y
  obtain ⟨t,ht⟩ := use z
  obtain ⟨d,hd⟩ := hc (comm_mem y x)
  obtain ⟨e,he⟩ := hc (comm_mem z x)
  obtain ⟨f,hf⟩ := hc (comm_mem z y)
  exact ⟨⟨r,s,t,d,e,f,hr.over hs hj hd,hr.over ht hj he,hs.over ht hj hf,
    hr.diamond hs ht hj hd he hf⟩,hr,hs,ht,hd,he,hf⟩

def axes (k : Fin 3) : Vec 3 := fun i => if k = i then 1 else 0
def fi (b : Bool) : F := if b then 1 else 0

theorem axes_all (v : Vec 3) : ∃ a b c : Bool, v =
    fi a • axes 0 + fi b • axes 1 + fi c • axes 2 := by
  have he (x : F) : ∃ b, fi b = x := by
    rcases casesF x with rfl|rfl
    · exact ⟨false,rfl⟩
    exact ⟨true,rfl⟩
  obtain ⟨a,ha⟩ := he (v 0)
  obtain ⟨b,hb⟩ := he (v 1)
  obtain ⟨c,hc⟩ := he (v 2)
  refine ⟨a,b,c,?_⟩
  rw [ha,hb,hc]
  funext i
  fin_cases i <;> simp [axes]

theorem fit_surj {j : N →* G} {x y z : G} {r : Triple N} (h : r.Fits j x y z)
    (proj : G →* Binary.V 3) (hk : j.range = proj.ker)
    (hx : proj x = Multiplicative.ofAdd (axes 0)) (hy : proj y = Multiplicative.ofAdd (axes 1))
    (hz : proj z = Multiplicative.ofAdd (axes 2)) : Function.Surjective h.hom := by
  intro g
  obtain ⟨l,m,n,he⟩ := axes_all (proj g).toAdd
  let t := (if l then r.X else 1)*(if m then r.Y else 1)*(if n then r.Z else 1)
  have ht : proj (h.hom t) = proj g := by
    change _ = Multiplicative.ofAdd (proj g).toAdd
    rw [he]
    simp only [t,map_mul,apply_ite (⇑h.hom),map_one,h.xval,h.yval,h.zval,
      apply_ite (⇑proj),hx,hy,hz]
    cases l <;> cases m <;> cases n <;> simp [fi]
  have hg : g * (h.hom t)⁻¹ ∈ j.range := by
    rw [hk,MonoidHom.mem_ker,map_mul,map_inv,ht,mul_inv_cancel]
  obtain ⟨a,ha⟩ := hg
  exact ⟨r.inc a * t,by rw [map_mul,h.base,ha,inv_mul_cancel_right]⟩

theorem represent [Finite G] (h : Shape G 4 3 2) :
    ∃ (i : Index) (t : Triple i.N), Nonempty (t.M ≃* G) := by
  obtain ⟨p,d,i,c,a,hc,_⟩ := coordinates h
  obtain ⟨t,ht⟩ := triple_of c.j c.inj (by rw [hc];exact p.core_le)
    (a.s (axes 0)) (a.s (axes 1)) (a.s (axes 2))
  have hs := fit_surj ht a.proj (hc.trans a.ker.symm) (a.lift _) (a.lift _) (a.lift _)
  have hc' : Nat.card t.M = Nat.card G := by
    have hh := h.size 0
    rw [series_zero,Subgroup.card_top] at hh
    rw [t.card,i.size,hh]
    decide +kernel
  exact ⟨i,t,⟨MulEquiv.ofBijective ht.hom
    ((Nat.bijective_iff_surjective_and_card _).mpr ⟨hs,hc'⟩)⟩⟩

end Gruppen2048.Flat.V
