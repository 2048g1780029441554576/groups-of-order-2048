module

public import Gruppen2048.ChainTwoCode
public import Gruppen2048.PcMarkUnique
public import Gruppen2048.PcPairQuotient
public import Gruppen2048.PcReduce

/-! # Masken skalarer Kozykel

Ein Kozykel j auf H mit Werten in F₂ hat zu Erzeugern xs mit Präsentation rs genau eine normale Maske, und zwei Kozykel
mit derselben Maske unterscheiden sich um einen Korand. -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.PC

def Law (H : Type) [Group H] (j : H → H → F) : Prop :=
  (∀ x, j 1 x = 0) ∧ (∀ x, j x 1 = 0) ∧ ∀ x y z, j x y + j (x*y) z = j y z + j x (y*z)

/-- Die zugehörige zentrale Erweiterung. -/
@[ext] structure Ext (H : Type) [Group H] (j : H → H → F) (l : Law H j) where
  x : H
  u : F

namespace Ext

variable {H : Type} [Group H] {j : H → H → F} {l : Law H j}

instance : Group (Ext H j l) where
  one := ⟨1,0⟩
  mul a b := ⟨a.x*b.x,a.u+b.u+j a.x b.x⟩
  inv a := ⟨a.x⁻¹,a.u+j a.x⁻¹ a.x⟩
  mul_assoc a b c := by
    refine Ext.ext (mul_assoc _ _ _) ?_
    change (a.u+b.u+j a.x b.x)+c.u+j (a.x*b.x) c.x = a.u+(b.u+c.u+j b.x c.x)+j a.x (b.x*c.x)
    linear_combination l.2.2 a.x b.x c.x
  one_mul a := by
    refine Ext.ext (one_mul _) ?_
    change 0+a.u+j 1 a.x = a.u; rw [l.1]; ring
  mul_one a := by
    refine Ext.ext (mul_one _) ?_
    change a.u+0+j a.x 1 = a.u; rw [l.2.1]; ring
  inv_mul_cancel a := by
    refine Ext.ext (inv_mul_cancel _) ?_
    change a.u+j a.x⁻¹ a.x+a.u+j a.x⁻¹ a.x = 0
    linear_combination (a.u+j a.x⁻¹ a.x) * (by decide : (2:F) = 0)

theorem mul_x (a b : Ext H j l) : (a*b).x = a.x*b.x := rfl
theorem mul_u (a b : Ext H j l) : (a*b).u = a.u+b.u+j a.x b.x := rfl

def proj : Ext H j l →* H where
  toFun a := a.x
  map_one' := rfl
  map_mul' _ _ := rfl

def z : Ext H j l := ⟨1,1⟩

theorem proj_surj : Function.Surjective (proj : Ext H j l →* H) := fun x => ⟨⟨x,0⟩,rfl⟩

theorem z_ne : (z : Ext H j l) ≠ 1 := fun h => one_ne_zero (congrArg u h)

theorem z_mul (a : Ext H j l) : z * a = ⟨a.x,a.u+1⟩ := by
  refine Ext.ext (one_mul _) ?_
  change 1+a.u+j 1 a.x = _; rw [l.1]; ring

theorem mul_z (a : Ext H j l) : a * z = ⟨a.x,a.u+1⟩ := by
  refine Ext.ext (mul_one _) ?_
  change a.u+1+j a.x 1 = _; rw [l.2.1]; ring

theorem z_center : (z : Ext H j l) ∈ Subgroup.center (Ext H j l) :=
  Subgroup.mem_center_iff.mpr fun a => (mul_z a).trans (z_mul a).symm

theorem z_sq : (z : Ext H j l)^2 = 1 := by
  rw [sq,z_mul]; exact Ext.ext rfl (by decide : (1+1 : F) = 0)

theorem ker_iff (a : Ext H j l) : proj a = 1 ↔ a = 1 ∨ a = z := by
  constructor
  · intro h
    rcases scalar_cases a.u with h' | h'
    · exact .inl (Ext.ext h h')
    · exact .inr (Ext.ext h h')
  · rintro (rfl | rfl) <;> rfl

end Ext

variable {H K : Type} [Group H] [Group K] {rs : PC.Code} {xs ys : List H} {j j' : H → H → F} {b b' : ℕ}

/-- j hat zu den Erzeugern xs die Maske b. -/
def Tag (l : Law H j) (rs : PC.Code) (xs : List H) (b : ℕ) : Prop :=
  ∃ ws : List (Ext H j l), Presents (liftCode rs b) (ws ++ [Ext.z]) ∧ ws.map Ext.proj = xs

namespace Tag

variable {l : Law H j} {l' : Law H j'}

theorem exist (l : Law H j) (hp : Presents rs xs) (hb : Bounded rs) : ∃ b ∈ normalBits rs, Tag l rs xs b := by
  obtain ⟨ws,b,hw,h⟩ := hp.exists_extension_bits hb (Ext.proj (l := l)) Ext.proj_surj Ext.z Ext.z_ne Ext.z_center Ext.ker_iff
  obtain ⟨ch,hlt,hn,h2⟩ := h.normalize hb Ext.z_center Ext.z_sq
  have hbd := (liftOf_iff.mp (liftCode_ok rs (b.val ^^^ delta rs ch)))
  have hmap (ys : List (Ext H j l)) (c : ℕ) : (PC.modify ys Ext.z c).map Ext.proj = ys.map Ext.proj := by
    induction ys generalizing c with
    | nil => rfl
    | cons y ys ih =>
      simp only [PC.modify,List.map_cons,ih,map_mul,map_pow]
      rw [show Ext.proj (Ext.z : Ext H j l) = 1 from rfl,one_pow,one_mul]
  -- überschüssige Bits oberhalb von liftSize spielen keine Rolle
  have hbits : ∃ c < 2^liftSize rs, liftCode rs c = liftCode rs (b.val ^^^ delta rs ch) ∧ ∀ i ∈ pivots rs, c.testBit i = false := by
    refine ⟨liftBits rs (liftCode rs (b.val ^^^ delta rs ch)),(liftCode_ok rs _).decode.2,(liftCode_ok rs _).decode.1,?_⟩
    have hd : delta rs ch < 2^liftSize rs := delta_lt rs ch
    have hb' : b.val < 2^liftSize rs := by rw [liftSize_eq hb]; exact b.isLt
    rw [liftBits_liftCode _ _ (Nat.xor_lt_two_pow hb' hd)]; exact hn
  obtain ⟨c,hc,he,hz⟩ := hbits
  rw [← he] at h2
  exact ⟨c,(mem_solutions hb c _).mpr ⟨hc,⟨_,_,_,h2⟩,hz⟩,_,h2,(hmap _ _).trans hw⟩

theorem unique (hb : Bounded rs) (h : Tag l rs xs b) (h' : Tag l rs xs b') (hn : b ∈ normalBits rs) (hn' : b' ∈ normalBits rs) :
    b = b' := by
  obtain ⟨ws,h1,h2⟩ := h
  obtain ⟨ws',h3,h4⟩ := h'
  exact (h1.mark_unique h3 hb hn hn' Ext.proj Ext.z_ne Ext.z_center Ext.ker_iff (h2.trans h4.symm)).1

/-- Wechsel der Erzeuger über ein Paarmodell. -/
theorem change (h : Tag l rs xs b) (hm : PairModel rs xs ys b b') : Tag l rs ys b' := by
  obtain ⟨ws,h1,h2⟩ := h
  obtain ⟨A,_,π,us,vs,z,h3,h4,h5,h6,h7⟩ := hm
  let e := h3.mulEquiv h1
  have he : (us ++ [z]).map e = ws ++ [Ext.z] := h3.map_mulEquiv h1
  rw [List.map_append,List.map_singleton] at he
  obtain ⟨e1,e2⟩ := List.append_inj' he rfl
  have ez : e z = Ext.z := List.singleton_inj.mp e2
  have hπ : ∀ a, Ext.proj (e a) = π a := by
    intro a
    obtain ⟨n,rfl⟩ := h3.exists_word_eq a
    have w1 := word_map (Ext.proj.comp e.toMonoidHom) (us ++ [z]) n
    have w2 := word_map π (us ++ [z]) n
    refine w1.symm.trans (Eq.trans ?_ w2)
    congr 1
    rw [List.map_append,List.map_append,h4]
    congr 1
    · rw [← h2,← e1,List.map_map]; rfl
    · rw [List.map_singleton,List.map_singleton,h5]
      exact congrArg (fun t => [Ext.proj t]) ez
  refine ⟨vs.map e,?_,?_⟩
  · have := h6.map_equiv e
    rwa [List.map_append,List.map_singleton,ez] at this
  · rw [List.map_map,← h7]
    exact List.map_congr_left fun a _ => hπ a

/-- Transport entlang eines Isomorphismus mit Korand. -/
theorem move {j' : K → K → F} {l' : Law K j'} (σ : H ≃* K) (f : H → F)
    (hf : ∀ x y, j x y + f (x*y) = f x + f y + j' (σ x) (σ y)) (h : Tag l rs xs b) : Tag l' rs (xs.map σ) b := by
  have f1 : f 1 = 0 := by
    have := hf 1 1
    rw [l.1,map_one,l'.1,one_mul] at this
    linear_combination -this
  let e : Ext H j l ≃* Ext K j' l' := {
    toFun := fun a => ⟨σ a.x,a.u + f a.x⟩
    invFun := fun a => ⟨σ.symm a.x,a.u + f (σ.symm a.x)⟩
    left_inv := fun a => by
      refine Ext.ext (σ.symm_apply_apply _) ?_
      change a.u + f a.x + f (σ.symm (σ a.x)) = a.u
      rw [σ.symm_apply_apply]; linear_combination (f a.x) * (by decide : (2:F) = 0)
    right_inv := fun a => by
      refine Ext.ext (σ.apply_symm_apply _) ?_
      change a.u + f (σ.symm a.x) + f (σ.symm a.x) = a.u
      linear_combination (f (σ.symm a.x)) * (by decide : (2:F) = 0)
    map_mul' := fun a c => by
      refine Ext.ext (map_mul σ _ _) ?_
      change a.u+c.u+j a.x c.x + f (a.x*c.x) = a.u + f a.x + (c.u + f c.x) + j' (σ a.x) (σ c.x)
      linear_combination hf a.x c.x }
  obtain ⟨ws,h1,h2⟩ := h
  have ez : e Ext.z = Ext.z := Ext.ext (map_one σ) (by change (1:F) + f 1 = 1; rw [f1,add_zero])
  refine ⟨ws.map e,?_,?_⟩
  · have := h1.map_equiv e
    rwa [List.map_append,List.map_singleton,ez] at this
  · rw [← h2,List.map_map,List.map_map]; rfl

/-- Gleiche Maske: gleich bis auf einen Korand. -/
theorem same (h : Tag l rs xs b) (h' : Tag l' rs xs b) :
    ∃ f : H → F, f 1 = 0 ∧ ∀ x y, j x y + f (x*y) = f x + f y + j' x y := by
  obtain ⟨ws,h1,h2⟩ := h
  obtain ⟨us,h3,h4⟩ := h'
  let e := h1.mulEquiv h3
  have he : (ws ++ [Ext.z]).map e = us ++ [Ext.z] := h1.map_mulEquiv h3
  rw [List.map_append,List.map_singleton] at he
  obtain ⟨e1,e2⟩ := List.append_inj' he rfl
  have ez : e Ext.z = Ext.z := List.singleton_inj.mp e2
  have hπ : ∀ a, (e a).x = a.x := by
    intro a
    obtain ⟨n,rfl⟩ := h1.exists_word_eq a
    have w1 := word_map ((Ext.proj (l := l')).comp e.toMonoidHom) (ws ++ [Ext.z]) n
    have w2 := word_map (Ext.proj (l := l)) (ws ++ [Ext.z]) n
    refine w1.symm.trans (Eq.trans ?_ w2)
    congr 1
    rw [List.map_append,List.map_append,h2]
    congr 1
    · rw [← h4,← e1,List.map_map]; rfl
    · exact congrArg (fun t => [Ext.proj t]) ez
  let f (x : H) : F := (e ⟨x,0⟩).u
  have hu (a : Ext H j l) : (e a).u = a.u + f a.x := by
    rcases scalar_cases a.u with h | h
    · have : a = ⟨a.x,0⟩ := Ext.ext rfl h
      rw [h,zero_add]; exact congrArg (fun t => (e t).u) this
    · have : a = Ext.z * ⟨a.x,0⟩ := by rw [Ext.z_mul]; exact Ext.ext rfl (h.trans (zero_add _).symm)
      have h5 : e a = Ext.z * e ⟨a.x,0⟩ := (congrArg e this).trans (by rw [map_mul,ez])
      rw [h5,Ext.z_mul,h]; exact add_comm _ _
  refine ⟨f,?_,fun x y => ?_⟩
  · change (e 1).u = 0; rw [map_one]; rfl
  · have h5 := congrArg Ext.u (map_mul e ⟨x,0⟩ ⟨y,0⟩)
    rw [Ext.mul_u,hu,hπ,hπ] at h5
    have h6 : 0+0+j x y + f (x*y) = f x + f y + j' x y := h5
    rwa [zero_add,zero_add] at h6

/-- Jede normale Maske kommt vor. -/
theorem real (hp : Presents rs xs) (hb : Bounded rs) (hn : b ∈ normalBits rs) :
    ∃ (j : H → H → F) (l : Law H j), Tag l rs xs b := by
  obtain ⟨G,iG,vs,hv⟩ := normal_sound hb hn
  obtain ⟨ws,z,hw⟩ := split_lift (G := G) (rs := rs) (b := b) ⟨vs,hv⟩
  obtain ⟨π,hs,hm,hz,hc,hk⟩ := hp.project hw hb (liftCode_ok rs b)
  have z2 : z*z = 1 := by
    have : π (z*z) = 1 := by rw [map_mul,(hk z).mpr (.inr rfl),mul_one]
    rcases (hk _).mp this with h | h
    · exact h
    · exact (hz (mul_eq_left.mp h)).elim
  have cz (a : G) : a*z = z*a := Subgroup.mem_center_iff.mp hc a
  classical
  let f (x : H) : G := if x = 1 then 1 else (hs x).choose
  have f1 : f 1 = 1 := ite_eq_left rfl
  have hf (x) : π (f x) = x := by
    by_cases h : x = 1
    · rw [h,f1,map_one]
    · dsimp only [f]; rw [ite_eq_right h]; exact (hs x).choose_spec
  let ζ (t : F) : G := if t = 0 then 1 else z
  have ζ0 : ζ 0 = 1 := ite_eq_left rfl
  have ζ1 : ζ 1 = z := ite_eq_right one_ne_zero
  have ζa (s t : F) : ζ (s+t) = ζ s * ζ t := by
    rcases scalar_cases s with rfl | rfl <;> rcases scalar_cases t with rfl | rfl
    · rw [add_zero,ζ0,mul_one]
    · rw [zero_add,ζ0,one_mul]
    · rw [add_zero,ζ0,mul_one]
    · rw [show (1+1:F) = 0 from by decide,ζ0,ζ1,z2]
  have ζc (a : G) (t : F) : a * ζ t = ζ t * a := by
    rcases scalar_cases t with rfl | rfl
    · rw [ζ0,mul_one,one_mul]
    · rw [ζ1,cz]
  have ζi {s t : F} (h : ζ s = ζ t) : s = t := by
    rcases scalar_cases s with rfl | rfl <;> rcases scalar_cases t with rfl | rfl
    · rfl
    · rw [ζ0,ζ1] at h; exact (hz h.symm).elim
    · rw [ζ0,ζ1] at h; exact (hz h).elim
    · rfl
  have πζ (t : F) : π (ζ t) = 1 := by
    rcases scalar_cases t with rfl | rfl
    · rw [ζ0,map_one]
    · rw [ζ1]; exact (hk z).mpr (.inr rfl)
  have hex (g : G) : ∃ t, g = ζ t * f (π g) := by
    have h1 : π (g * (f (π g))⁻¹) = 1 := by rw [map_mul,map_inv,hf,mul_inv_cancel]
    rcases (hk _).mp h1 with h | h
    · exact ⟨0,by rw [ζ0,one_mul]; exact mul_inv_eq_one.mp h⟩
    · exact ⟨1,by rw [ζ1]; exact mul_inv_eq_iff_eq_mul.mp h⟩
  choose j hj using fun x y => hex (f x * f y)
  have hj (x y) : f x * f y = ζ (j x y) * f (x*y) := by
    have := hj x y; rwa [map_mul,hf,hf] at this
  have l : Law H j := by
    refine ⟨fun x => ?_,fun x => ?_,fun x y w => ?_⟩
    · have := hj 1 x; rw [f1,one_mul,one_mul] at this
      exact ζi ((right_eq_mul.mp this).trans ζ0.symm)
    · have := hj x 1; rw [f1,mul_one,mul_one] at this
      exact ζi ((right_eq_mul.mp this).trans ζ0.symm)
    · have h1 : f x * f y * f w = ζ (j x y + j (x*y) w) * f (x*y*w) := by
        rw [hj,mul_assoc (ζ _),hj,ζa,mul_assoc (ζ _) (ζ _)]
      have h2 : f x * (f y * f w) = ζ (j y w + j x (y*w)) * f (x*(y*w)) := by
        rw [hj,← mul_assoc,ζc,mul_assoc (ζ _),hj,ζa,mul_assoc (ζ _) (ζ _)]
      rw [mul_assoc (f x),h2,mul_assoc x] at h1
      exact (ζi (mul_right_cancel h1)).symm
  refine ⟨j,l,?_⟩
  let g : Ext H j l →* G := {
    toFun := fun a => ζ a.u * f a.x
    map_one' := by change ζ 0 * f 1 = 1; rw [ζ0,f1,one_mul]
    map_mul' := fun a c => by
      change ζ (a.u+c.u+j a.x c.x) * f (a.x*c.x) = (ζ a.u * f a.x) * (ζ c.u * f c.x)
      rw [ζa,mul_assoc,← hj,ζa,mul_assoc,mul_assoc,← mul_assoc (f a.x),ζc (f a.x),mul_assoc] }
  have hg (a) : π (g a) = a.x := by change π (ζ a.u * f a.x) = _; rw [map_mul,πζ,one_mul,hf]
  have bij : Function.Bijective g := by
    constructor
    · intro a c h
      have hx : a.x = c.x := by rw [← hg,← hg,h]
      refine Ext.ext hx (ζi ?_)
      have h2 : ζ a.u * f a.x = ζ c.u * f c.x := h
      rw [hx] at h2; exact mul_right_cancel h2
    · intro y
      obtain ⟨t,ht⟩ := hex y
      exact ⟨⟨π y,t⟩,ht.symm⟩
  let e := MulEquiv.ofBijective g bij
  have ez : e Ext.z = z := by change ζ 1 * f 1 = z; rw [ζ1,f1,mul_one]
  refine ⟨ws.map e.symm,?_,?_⟩
  · have := hw.map_equiv e.symm
    rwa [List.map_append,List.map_singleton,← ez,e.symm_apply_apply] at this
  · rw [← hm,List.map_map]
    refine List.map_congr_left fun a _ => ?_
    change (e.symm a).x = π a
    rw [← hg]; exact congrArg π (e.apply_symm_apply a)

end Tag
end Gruppen2048.Chain.Two
