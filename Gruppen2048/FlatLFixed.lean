module
public import Gruppen2048.FlatLMeta
public import Gruppen2048.FlatLUnique

/-! Bei festgehaltenen w und z bleibt genau der Basiswechsel. -/
@[expose] public section
namespace Gruppen2048.Flat.L.Data

open scoped commutatorElement
open Binary
variable {d : ℕ} {a b : Data d}

def Linear (a b : Data d) : Prop :=
  b.i = a.i ∧ ∃ L : Vec d ≃ₗ[F] Vec d, (∀ x, b.t x = a.t (L x)) ∧ ∀ x, b.qval x = a.qval (L x)

theorem linear_iso (h : a.Linear b) : Nonempty (b.M ≃* a.M) := by
  obtain ⟨i,t,ht,hb,q⟩ := a
  obtain ⟨j,s,hs,hc,r⟩ := b
  obtain ⟨hi,L,hL,hq⟩ := h
  change j = i at hi
  subst j
  let a : Data d := ⟨i,t,ht,hb,q⟩
  let b : Data d := ⟨i,s,hs,hc,r⟩
  change ∀ x, s x = t (L x) at hL
  let p : Place (action i ∘ s) a.M := {
    i := a.j
    s := fun x => a.fac.lift (L x)
    zero := by rw [map_zero]; rfl
    bij := by
      have hh : (fun x : K i × Vec d => a.j x.1 * a.fac.lift (L x.2)) =
          a.split.symm ∘ (Equiv.prodCongr (Equiv.refl _) L.toEquiv) := by
        funext x
        exact a.fac.base_mul _ _
      rw [hh]
      exact a.split.symm.bijective.comp (Equiv.bijective _)
    cross := by
      intro x k
      rw [Function.comp_apply,hL]
      exact a.lift_j _ _
    closed x y := ⟨a.fac.f (L x) (L y),by rw [map_add]; exact a.fac.lift_mul _ _⟩ }
  apply (b.fac.iso_iff (centerBit _)).mpr
  refine ⟨p,fun x => ?_⟩
  change a.fac.lift (L x) * a.fac.lift (L x) = a.j (b.fac.f x x)
  rw [a.fac.square,a.fac_eq,b.fac_eq]
  change a.j (alter (corr i (t (L x)) (t (L x))) (a.qval (L x))) =
    a.j (alter (corr i (s x) (s x)) (b.qval x))
  rw [hL,show b.qval x = a.qval (L x) from hq x]

theorem same_index (f : b.M ≃* a.M) (hw : f (b.j w) = a.j w) (hz : f (b.j z) = a.j z) :
    b.i = a.i := by
  let j := f.toMonoidHom.comp b.j
  have hw' : j w = a.j w := hw
  have hz' : j z = a.j z := hz
  have hr : j r = a.j r := by
    rw [r_eq,map_commutatorElement,hw',hz',← map_commutatorElement,← r_eq]
  have hv : j v = a.j v := by rw [← w_four,map_pow,hw',← map_pow,w_four]
  apply index_of j (f.injective.comp b.j_inj)
  · rw [hv,hz']
    exact (signs a.j).1
  · rw [hv,hr,hw']
    exact (signs a.j).2.1
  · rw [hr,hz',hw']
    exact (signs a.j).2.2

theorem fixed (f : b.M ≃* a.M) (hw : f (b.j w) = a.j w) (hz : f (b.j z) = a.j z) :
    a.Linear b := by
  have hi := same_index f hw hz
  obtain ⟨i,t,ht,hb,q⟩ := a
  obtain ⟨j,s,hs,hc,r'⟩ := b
  change j = i at hi
  subst j
  let a : Data d := ⟨i,t,ht,hb,q⟩
  let b : Data d := ⟨i,s,hs,hc,r'⟩
  have hj (k : K i) : f (b.j k) = a.j k :=
    DFunLike.congr_fun (show f.toMonoidHom.comp b.j = a.j from detect hw hz) k
  let g (x) := f (b.fac.lift x)
  have he (k : K i) (x) : (f (⟨k,x⟩ : b.M)).v = (g x).v := by
    have hh : (⟨k,x⟩ : b.M) = b.j k * b.fac.lift x := (b.fac.base_mul _ _).symm
    rw [hh,map_mul,hj,Factor.Model.mul_v]
    exact zero_add _
  have hm (x y) : (g (x+y)).v = (g x).v + (g y).v := by
    change _ = (g x*g y).v
    have hh : g x * g y = f (⟨b.fac.f x y,x+y⟩ : b.M) := by
      unfold g
      rw [← map_mul,b.fac.lift_mul,b.fac.base_mul]
    rw [hh]
    exact (he _ _).symm
  let L : Vec d →ₗ[F] Vec d := {
    toFun := fun x => (g x).v
    map_add' := hm
    map_smul' := by
      intro c x
      have hh : g 0 = 1 := map_one f
      rcases casesF c with rfl|rfl <;> simp [hh] <;> rfl }
  have hb' : Function.Bijective L := by
    have hu : Function.Surjective L := by
      intro x
      obtain ⟨⟨k,y⟩,h⟩ := f.surjective (a.fac.lift x)
      exact ⟨y,(he k y).symm.trans (congrArg Factor.Model.v h)⟩
    exact (Finite.surjective_iff_bijective).mp hu
  have step (x) : s x = t (L x) ∧ b.qval x = a.qval (L x) := by
    have hh (k : K i) : (g x).a * act (t (L x)) k = act (s x) k * (g x).a := by
      have h := congrArg f (b.lift_j x k)
      rw [map_mul,map_mul,hj,hj] at h
      change g x * a.j k = a.j (act (s x) k) * g x at h
      have he := congrArg Factor.Model.a h
      rw [a.left_j,a.right_j] at he
      exact he
    have hx := uniq i (g x).a _ _ (ht.bound (L x)) (hs.bound x) (hh w) (hh z)
    refine ⟨hx.symm,?_⟩
    have hcomm (k : K i) : (g x).a * k = k * (g x).a := by
      obtain ⟨u,rfl⟩ := (action i (t (L x))).surjective k
      change _ * act (t (L x)) u = act (t (L x)) u * _
      rw [hh,hx]
    have hsq : (g x).a * act (t (L x)) (g x).a = 1 := by
      rcases center i _ (hcomm w) (hcomm z) with he|he
      · rw [he,act,act_one,one_mul]
      rw [he,show act (t (L x)) (v : K i) = v from
        by have h := (centerBit i).fixed (action i (t (L x))) 1
           change act (t (L x)) (bitV i 1) = bitV i 1 at h
           rwa [bitV_one] at h,(v_prop _).2]
    have hq : g x*g x = a.j (b.fac.f x x) := by
      unfold g
      rw [← map_mul,b.fac.square]
      exact hj _
    rw [a.sq,b.fac_eq] at hq
    have he := a.j_inj hq
    change alter ((g x).a * act (t (L x)) (g x).a * corr i (t (L x)) (t (L x))) (a.qval (L x)) =
      alter (corr i (s x) (s x)) (b.qval x) at he
    rw [hsq,one_mul,hx] at he
    exact alter_inj _ he.symm
  exact ⟨rfl,LinearEquiv.ofBijective L hb',fun x => (step x).1,fun x => (step x).2⟩

end Gruppen2048.Flat.L.Data
