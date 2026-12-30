module
public import Gruppen2048.ShortMarkCount
public import Gruppen2048.ShortMarkSum

/-! Wechsel von Quotient, Modulbasis und Wirkung. Die Charakteristik von
P₃ macht diese Verträglichkeit auch notwendig. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC Ext Descent State
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q A B : Type} [Group Q] [AddCommGroup A] [AddCommGroup B]
  {φ : Q →* AddAut A} {ψ : Q →* AddAut B}

abbrev Exact3 (f : cocycles φ) := series (Ext f) 3 = (proj f).ker

def Related (φ : Q →* AddAut A) (ψ : Q →* AddAut B) : Prop :=
  ∃ (α : Q ≃* Q) (β : A ≃+ B), ∀ x a, β (φ x a) = ψ (α x) (β a)

theorem necessary {f : cocycles φ} {f' : cocycles ψ} (hf : Exact3 f)
    (hf' : Exact3 f') (e : Ext f ≃* Ext f') : Related φ ψ := by
  have he : (proj f).ker.map e.toMonoidHom = (proj f').ker := by
    rw [← hf,← hf',series_iso]
  have hk (u : Ext f) : (e u).x = 1 ↔ u.x = 1 := by
    have : e u ∈ (proj f').ker ↔ u ∈ (proj f).ker := by
      rw [← he]; exact Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective
    exact this
  -- Abbildung auf dem Quotienten
  let α' : Q →* Q := {
    toFun x := (e (sec f x)).x
    map_one' := by
      have : sec f 1 = 1 := rfl
      rw [this,map_one]; rfl
    map_mul' x y := by
      have h1 := congrArg (fun u => (e u).x) (sec_mul (f := f) x y)
      simp only [map_mul,mul_x] at h1
      rw [(hk (inc f _)).mpr rfl,one_mul] at h1
      exact h1.symm }
  have hα (u : Ext f) : (e u).x = α' u.x := by
    have : u = inc f u.a * sec f u.x := (inc_sec _ _).symm
    conv_lhs => rw [this]
    rw [map_mul,mul_x,(hk (inc f _)).mpr rfl,one_mul]
    rfl
  have hαb : Function.Bijective α' := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro x hx
      exact (hk (sec f x)).mp hx
    · intro y
      obtain ⟨u,hu⟩ := e.surjective (sec f' y)
      exact ⟨u.x,by rw [← hα,hu]; rfl⟩
  let α := MulEquiv.ofBijective α' hαb
  let ν' : A →+ B := {
    toFun a := (e (inc f a)).a
    map_zero' := by
      have : inc f 0 = 1 := rfl
      rw [this,map_one]; rfl
    map_add' a b := by
      rw [inc_add,map_mul,mul_a,(hk (inc f a)).mpr rfl,act_one,f'.property.1,add_zero] }
  have hν (a : A) : e (inc f a) = inc f' (ν' a) := Ext.ext rfl ((hk (inc f a)).mpr rfl)
  have hνb : Function.Bijective ν' := by
    constructor
    · intro a b hab
      exact inc_injective (e.injective (by rw [hν,hν,hab]))
    · intro b
      obtain ⟨u,hu⟩ := e.surjective (inc f' b)
      have hx : u.x = 1 := (hk u).mp (by rw [hu]; rfl)
      refine ⟨u.a,inc_injective (f := f') ?_⟩
      rw [← hν,← hu]
      exact congrArg e (Ext.ext rfl hx.symm)
  let ν : A ≃+ B := AddEquiv.ofBijective ν' hνb
  let c (x : Q) : B := -(e (sec f (α.symm x))).a
  have hs (x : Q) : e (sec f x) = ⟨-c (α x),α x⟩ :=
    Ext.ext (by simp [c]) rfl
  refine ⟨α,ν,fun x a => ?_⟩
  have h1 := congrArg e (Ext.sec_inc (f := f) x a)
  rw [map_mul,map_mul,hs,hν,hν] at h1
  have h2 := congrArg Ext.a h1
  simp only [mul_a,inc,act_one,f'.property.1,f'.property.2.1,add_zero] at h2
  rw [add_comm] at h2
  exact (add_right_cancel h2).symm

theorem Related.symm (h : Related φ ψ) : Related ψ φ := by
  obtain ⟨α,β,h⟩ := h
  refine ⟨α.symm,β.symm,fun x a => ?_⟩
  apply β.injective
  simp [h]

theorem Related.transfer (h : Related φ ψ) (f : cocycles φ) (hf : Exact3 f) :
    ∃ f' : cocycles ψ, Exact3 f' ∧ Nonempty (Ext f ≃* Ext f') := by
  obtain ⟨α,β,h⟩ := h
  let f' : cocycles ψ := ⟨fun x y => β (f.val (α.symm x) (α.symm y)),by
    refine ⟨fun x => ?_,fun x => ?_,fun x y z => ?_⟩
    · simp [f.property.1]
    · simp [f.property.2.1]
    · dsimp only
      rw [map_mul,map_mul,← map_add,f.property.2.2,map_add,h,α.apply_symm_apply]⟩
  let e : Ext f ≃* Ext f' := {
    toFun u := ⟨β u.a,α u.x⟩
    invFun u := ⟨β.symm u.a,α.symm u.x⟩
    left_inv u := Ext.ext (β.symm_apply_apply _) (α.symm_apply_apply _)
    right_inv u := Ext.ext (β.apply_symm_apply _) (α.apply_symm_apply _)
    map_mul' u v := by
      apply Ext.ext
      · simp only [mul_a,f',map_add,α.symm_apply_apply,h]
      · exact map_mul α _ _ }
  refine ⟨f',?_,⟨e⟩⟩
  unfold Exact3
  rw [← series_iso e 3,hf]
  ext u
  obtain ⟨v,rfl⟩ := e.surjective u
  change e.toMonoidHom v ∈ _ ↔ _
  rw [Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective]
  change v.x = 1 ↔ α v.x = 1
  simp

theorem same_class {f g : cocycles φ} (hf : Exact3 f) (hg : Exact3 g) :
    Nonempty (Ext f ≃* Ext g) ↔
      ∃ s : pairs φ, s • (QuotientAddGroup.mk f : Classes φ) = QuotientAddGroup.mk g := by
  rw [← same_iff]
  constructor
  · rintro ⟨e⟩
    exact ⟨e,by rw [← hf,← hg,series_iso]⟩
  · rintro ⟨e,_⟩
    exact ⟨e⟩

#print axioms necessary
#print axioms Related.transfer
#print axioms same_class
end Gruppen2048.Fifth.ShortMark
