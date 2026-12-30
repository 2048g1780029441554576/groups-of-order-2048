module
public import Gruppen2048.FlatVScene

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {G : Type} [Group G] {i : Index} {p : Triple i.N}

def tailWord (x y z : G) (l m n : Bool) :=
  (if l then x else 1)*(if m then y else 1)*(if n then z else 1)

def Free (a x y z : G) :=
  ∀ s l m n : Bool, (if s then a else 1) * tailWord x y z l m n ∈ series G 1 →
    s = false ∧ l = false ∧ m = false ∧ n = false

theorem Valid.free (h : Valid p) : Free (p.inc i.Z) p.X p.Y p.Z := by
  intro s l m n he
  rw [h.first_eq] at he
  obtain ⟨k,hk,hk'⟩ := he
  have ht (x y : p.M) : (x*y).flag = (x.flag ^^ y.flag) := rfl
  have hn := congrArg Step.M.flag hk'
  change false = ((if s then p.inc i.Z else 1)*tailWord p.X p.Y p.Z l m n).flag at hn
  simp only [tailWord,ht,apply_ite Step.M.flag] at hn
  have hn' : n = false := by
    cases s <;> cases l <;> cases m <;> cases n <;> first | rfl | exact (Bool.false_ne_true hn).elim
  subst n
  have hm := congrArg (fun a : p.M => a.low.flag) hk'
  have hm' : m = false := by
    cases s <;> cases l <;> cases m <;> first | rfl | exact (Bool.false_ne_true hm).elim
  subst m
  have hl := congrArg (fun a : p.M => a.low.low.flag) hk'
  have hl' : l = false := by
    cases s <;> cases l <;> first | rfl | exact (Bool.false_ne_true hl).elim
  subst l
  simp only [tailWord,Bool.false_eq_true,↓reduceIte,mul_one] at hk'
  cases s
  · exact ⟨rfl,rfl,rfl,rfl⟩
  have hu : k = i.Z := p.inj hk'
  have ho : ∀ l, oddZ (L.z : K l) = true := by decide +kernel
  rw [hu] at hk
  exact (Bool.false_ne_true ((show Index.odd i.Z = false from hk).symm.trans (ho _))).elim

theorem Triple.Fits.outside {j : i.N →* G} {x y z : G}
    (c : p.Fits j x y z) (h : Valid p) (u : Free (j i.Z) x y z)
    (l m n : Bool) (k : i.N) (he : j k * tailWord x y z l m n = 1) :
    l = false ∧ m = false ∧ n = false := by
  let s := Index.odd k
  let a := if s then i.Z else 1
  have hn : Index.odd a = s := by
    have ho : ∀ l, oddZ (L.z : K l) = true := by decide +kernel
    unfold a
    cases s
    · exact o1 _
    exact ho _
  have hx : a*k⁻¹ ∈ i.phi := by
    change Index.odd _ = false
    rw [Index.odd_mulN,hn]
    have hv := Index.odd_mulN k k⁻¹
    rw [mul_inv_cancel,show Index.odd (1 : i.N) = false from o1 _] at hv
    exact hv.symm
  have hs : j (a*k⁻¹) ∈ series G 1 := phi_lower (h.reached c).1 (h.reached c).2 ⟨_,hx,rfl⟩
  rw [map_mul,map_inv,inv_eq_of_mul_eq_one_right he] at hs
  unfold a at hs
  rw [apply_ite j,map_one] at hs
  exact (u _ _ _ _ hs).2

theorem Triple.Fits.inj_of {j : i.N →* G} {x y z : G}
    (c : p.Fits j x y z) (h : Valid p) (u : Free (j i.Z) x y z) (hj : Function.Injective j) :
    Function.Injective c.hom := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  obtain ⟨k,l,m,n,rfl⟩ := p.all a
  simp only [map_mul,c.base,apply_ite (⇑c.hom),c.xval,c.yval,c.zval,map_one] at ha
  obtain ⟨rfl,rfl,rfl⟩ := c.outside h u l m n k (by simp only [tailWord,← mul_assoc];exact ha)
  simp only [Bool.false_eq_true,↓reduceIte,mul_one] at ha ⊢
  rw [hj (ha.trans j.map_one.symm),map_one]

theorem Free.transport {D : Type} [Group D] {a x y z : G} (h : Free a x y z) (e : G ≃* D) :
    Free (e a) (e x) (e y) (e z) := by
  intro s l m n he
  apply h
  have hs : e ((if s then a else 1)*tailWord x y z l m n) ∈ series D 1 := by
    simp only [tailWord,map_mul,apply_ite (⇑e),map_one];exact he
  rw [← series_map e.toMonoidHom e.surjective] at hs
  obtain ⟨b,hb,hb'⟩ := hs
  rwa [← e.injective hb']
end Gruppen2048.Flat.V
