module

public import Gruppen2048.FifthKette

/-! Isomorphismen zwischen zulässigen Erweiterungen verschiedener Moduln und Labels. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext Descent State LastPair ThirdSingle Chain
open scoped commutatorElement

variable {Q : Type} [Group Q] {A A' : Type} [AddCommGroup A] [AddCommGroup A'] {φ : Q →* AddAut A} {φ' : Q →* AddAut A'}
  {μ ν : A →+ ZMod 2} {μ' ν' : A' →+ ZMod 2}

theorem series_mem {G H : Type} [Group G] [Group H] (e : G ≃* H) (i : ℕ) (x : G) : e x ∈ series H i ↔ x ∈ series G i := by
  rw [← series_iso e i]
  exact Subgroup.mem_map_equiv.trans (by rw [e.symm_apply_apply])

theorem adm_transfer {G : Type} [Group G] {f : cocycles φ} (e : Ext f ≃* G) (h2 : ∀ a, e (inc f a) ∈ series G 2)
    (h3 : ∀ a, e (inc f a) ∈ series G 3 ↔ μ a = 0) (h4 : ∀ a, e (inc f a) ∈ series G 4 ↔ μ a = 0 ∧ ν a = 0)
    (hs : ∀ u : Ext f, e u ∈ series G 3 → u.x = 1) : Adm f μ ν where
  two u hu := by
    have := h2 u.a
    rw [series_mem] at this
    rwa [mem_ker.mp hu]
  three := by
    ext u
    constructor
    · intro hu
      have hx := hs u ((series_mem e 3 u).mpr hu)
      refine ⟨hx,(h3 u.a).mp ?_⟩
      rw [series_mem]; rwa [← mem_ker.mp (show u ∈ (proj f).ker from hx)]
    · rintro ⟨hx,hu⟩
      rw [mem_ker.mp (show u ∈ (proj f).ker from hx),← series_mem e]; exact (h3 _).mpr hu
  four := by
    ext u
    constructor
    · intro hu
      have hx := hs u ((series_mem e 3 u).mpr (series_antitone (by decide : 3 ≤ 4) hu))
      refine ⟨hx,(h4 u.a).mp ?_⟩
      rw [series_mem]; rwa [← mem_ker.mp (show u ∈ (proj f).ker from hx)]
    · rintro ⟨hx,hu⟩
      rw [mem_ker.mp (show u ∈ (proj f).ker from hx),← series_mem e]; exact (h4 _).mpr hu

/-- Eine zulässige Erweiterung liest μ, ν an der Reihe ab. -/
theorem _root_.Gruppen2048.Fifth.Adm.read {f : cocycles φ} (H : Adm f μ ν) (a : A) : (inc f a ∈ series (Ext f) 3 ↔ μ a = 0) ∧ (inc f a ∈ series (Ext f) 4 ↔ μ a = 0 ∧ ν a = 0) := by
  rw [H.three,H.four]; exact ⟨inc_third f μ a,inc_fourth f μ ν a⟩

/-- Ein kerntreuer Isomorphismus zerfällt in α und β. -/
theorem iso_parts {f : cocycles φ} {f' : cocycles φ'} (e : Ext f ≃* Ext f') (hk : ∀ u, (e u).x = 1 ↔ u.x = 1) :
    ∃ (α : Q ≃* Q) (β : A ≃+ A'), (∀ a, e (inc f a) = inc f' (β a)) ∧ ∀ x a, β (φ x a) = φ' (α x) (β a) := by
  have hk' (u) : (e.symm u).x = 1 ↔ u.x = 1 := by rw [← hk,e.apply_symm_apply]
  have h1 (a : A) : e (inc f a) = inc f' (e (inc f a)).a := mem_ker.mp ((hk _).mpr rfl : (e (inc f a)).x = 1)
  have h2 (a : A') : e.symm (inc f' a) = inc f (e.symm (inc f' a)).a := mem_ker.mp ((hk' _).mpr rfl : (e.symm (inc f' a)).x = 1)
  let β : A ≃+ A' := {
    toFun a := (e (inc f a)).a
    invFun a := (e.symm (inc f' a)).a
    left_inv a := by
      change (e.symm (inc f' (e (inc f a)).a)).a = a
      rw [← h1,e.symm_apply_apply]; rfl
    right_inv a := by
      change (e (inc f (e.symm (inc f' a)).a)).a = a
      rw [← h2,e.apply_symm_apply]; rfl
    map_add' a b := by
      apply inc_injective (f := f')
      change inc f' (e (inc f (a+b))).a = inc f' ((e (inc f a)).a + (e (inc f b)).a)
      rw [← h1 (a+b),inc_add (f := f'),← h1 a,← h1 b,inc_add,map_mul] }
  have hβ (a : A) : e (inc f a) = inc f' (β a) := h1 a
  have hx (u : Ext f) : (e u).x = (e (sec f u.x)).x := by
    have : u = inc f u.a * sec f u.x := (inc_sec _ _).symm
    conv_lhs => rw [this,map_mul,hβ,mul_x]
    exact one_mul _
  have hy (u : Ext f') : (e.symm u).x = (e.symm (sec f' u.x)).x := by
    have : u = inc f' u.a * sec f' u.x := (inc_sec _ _).symm
    conv_lhs => rw [this,map_mul,h2,mul_x]
    exact one_mul _
  let α : Q ≃* Q := {
    toFun x := (e (sec f x)).x
    invFun x := (e.symm (sec f' x)).x
    left_inv x := by change (e.symm (sec f' (e (sec f x)).x)).x = x; rw [← hy,e.symm_apply_apply]; rfl
    right_inv x := by change (e (sec f (e.symm (sec f' x)).x)).x = x; rw [← hx,e.apply_symm_apply]; rfl
    map_mul' x y := by
      change (e (sec f (x*y))).x = _
      rw [← mul_x,← map_mul,hx (sec f x * sec f y)]; rfl }
  refine ⟨α,β,hβ,fun x a => ?_⟩
  apply inc_injective (f := f')
  apply mul_right_cancel (b := e (sec f x))
  rw [← hβ,← map_mul,← Ext.sec_inc,map_mul,hβ]
  have : e (sec f x) = inc f' (e (sec f x)).a * sec f' (α x) := (inc_sec _ _).symm
  rw [this,mul_assoc,Ext.sec_inc,← mul_assoc,← mul_assoc,← inc_add,← inc_add,add_comm]

/-- Isomorphismus zulässiger Erweiterungen: fahnentreue Zerlegung. -/
theorem adm_iso {c : Q} {us xs : Set Q} (B : Base Q c us xs) (T : Tri φ μ ν) (T' : Tri φ' μ' ν') {f : cocycles φ} {f' : cocycles φ'}
    (H : Adm f μ ν) (H' : Adm f' μ' ν') (e : Ext f ≃* Ext f') :
    ∃ (α : Q ≃* Q) (β : A ≃+ A'), (∀ x a, β (φ x a) = φ' (α x) (β a)) ∧ (∀ a, μ a = 0 ↔ μ' (β a) = 0) ∧
      ∀ a, (μ a = 0 ∧ ν a = 0) ↔ (μ' (β a) = 0 ∧ ν' (β a) = 0) := by
  have hr := radical_map (H.five T) (H'.five T') e
  rw [H.radical_eq B T,H'.radical_eq B T'] at hr
  obtain ⟨α,β,h1,h2⟩ := iso_parts e fun u => by
    change e u ∈ (proj f').ker ↔ u ∈ (proj f).ker
    rw [← hr]
    exact Subgroup.mem_map_iff_mem e.injective
  refine ⟨α,β,h2,fun a => ?_,fun a => ?_⟩
  · rw [← (H.read a).1,← series_mem e,h1,(H'.read _).1]
  · rw [← (H.read a).2,← series_mem e,h1,(H'.read _).2]

/-- Verschieben entlang (α,β). -/
theorem adm_move {f : cocycles φ} (α : Q ≃* Q) (β : A ≃+ A') (hc : ∀ x a, β (φ x a) = φ' (α x) (β a)) (h1 : ∀ a, μ a = 0 ↔ μ' (β a) = 0)
    (h2 : ∀ a, (μ a = 0 ∧ ν a = 0) ↔ (μ' (β a) = 0 ∧ ν' (β a) = 0)) (H : Adm f μ ν) :
    ∃ f' : cocycles φ', Adm f' μ' ν' ∧ Nonempty (Ext f' ≃* Ext f) := by
  let f' : cocycles φ' := ⟨fun x y => β (f.val (α.symm x) (α.symm y)),by
    refine ⟨fun x => by simp [f.property.1],fun x => by simp [f.property.2.1],fun x y z => ?_⟩
    have h := congrArg β (f.property.2.2 (α.symm x) (α.symm y) (α.symm z))
    rw [map_add,map_add,hc,α.apply_symm_apply] at h
    simpa only [map_mul] using h⟩
  let e : Ext f' ≃* Ext f := {
    toFun u := ⟨β.symm u.a,α.symm u.x⟩
    invFun u := ⟨β u.a,α u.x⟩
    left_inv u := by simp
    right_inv u := by simp
    map_mul' u v := by
      refine Ext.ext ?_ (map_mul α.symm _ _)
      apply β.injective
      simp only [mul_a,mul_x,map_add,hc,α.apply_symm_apply,β.apply_symm_apply]; rfl }
  have hi (a : A') : e (inc f' a) = inc f (β.symm a) := Ext.ext rfl (map_one α.symm)
  refine ⟨f',adm_transfer e (fun a => ?_) (fun a => ?_) (fun a => ?_) (fun u hu => ?_),⟨e⟩⟩
  · rw [hi]; exact H.two (show inc f _ ∈ (proj f).ker from rfl)
  · rw [hi,(H.read _).1,h1,β.apply_symm_apply]
  · rw [hi,(H.read _).2,h2,β.apply_symm_apply]
  · rw [H.three] at hu
    have : α.symm u.x = 1 := hu.1
    exact (map_eq_one_iff α.symm α.symm.injective).mp this

variable {rs : Code} {xs : List Q} (hp : PC.Presents rs xs) (hr : relAll rs = true) {t : Typ A} (h : t.Good)

/-- Fahnentreue Kerneinbettung. -/
structure Flagged {G : Type} [Group G] (t : Typ A) (N : Subgroup G) (i : Multiplicative A ≃* N) : Prop where
  three : ∀ a, (i (.ofAdd a) : G) ∈ series G 3 ↔ t.μ a = 0
  four : ∀ a, (i (.ofAdd a) : G) ∈ series G 4 ↔ t.μ a = 0 ∧ t.ν a = 0

include hp hr h in
/-- Jede Gruppe mit passendem Radikal und Kern kommt über einem Label vor. -/
theorem exists_label (hx : rs.length = 8) (hS : series Q 1 = lastGens xs 4) {G : Type} [Group G] (hG : Five G) (j : Q ≃* G ⧸ radical hG)
    (i : Multiplicative A ≃* radical hG) (hi : Flagged t _ i) :
    ∃ y < 256, ∃ f : cocycles (t.phiL hp hr h y), Adm f t.μ t.ν ∧ Nonempty (Ext f ≃* G) := by
  obtain ⟨φ,f,e,he,h1,_⟩ := exists_ext (radical hG) (fun a ha b hb => radical_commute hG ha hb) i j
  have hmem (a : A) : e (inc f a) ∈ radical hG := by rw [h1]; exact (i _).2
  have hA : Adm f t.μ t.ν := adm_transfer e (fun a => (hmem a).1) (fun a => by rw [h1]; exact hi.three a) (fun a => by rw [h1]; exact hi.four a)
    fun u hu => by
      have := third_le_radical hG hu
      rw [← he] at this
      exact (Subgroup.mem_map_iff_mem e.injective).mp this
  have hd (x : Q) (a : A) : t.μ (φ x a - a) = 0 ∧ t.ν (φ x a - a) = 0 := by
    rw [← hi.four,← h1]
    have h2 : incHom f (.ofAdd (φ x a - a)) = ⁅sec f x,incHom f (.ofAdd a)⁆ := (inc_br f (sec f x) a).symm
    change e (incHom f (.ofAdd (φ x a - a))) ∈ _
    rw [h2,← commutatorElement_inv,map_inv,map_commutatorElement]
    exact inv_mem ((hmem a).2.2 _)
  have hU (x : Q) : ∃ s u, φ x = t.U h.toCore s u := h.toCore.isU (φ x)
    (fun a => by have := (hd x a).1; rwa [map_sub,sub_eq_zero] at this) (fun a => by have := (hd x a).2; rwa [map_sub,sub_eq_zero] at this)
  choose s u hsu using hU
  obtain ⟨n0,n1,n2⟩ := h.top
  obtain ⟨p0,p1,p2⟩ := h.mid
  have inj {a b c d : ZMod 2} (hh : t.U h.toCore a b = t.U h.toCore c d) : a = c ∧ b = d := by
    have e1 := DFunLike.congr_fun hh p0
    have e2 := DFunLike.congr_fun hh n0
    rw [t.U_apply,t.U_apply,p1,p2] at e1
    rw [t.U_apply,t.U_apply,n1,n2] at e2
    have e1 := h.toCore.zs_inj (add_left_cancel e1)
    have e2 := h.toCore.zs_inj (add_left_cancel e2)
    simp only [mul_one,mul_zero,add_zero,zero_add] at e1 e2
    exact ⟨e1,e2⟩
  have hone : s 1 = 0 ∧ u 1 = 0 := inj (by rw [← hsu,map_one,h.toCore.U_zero])
  have hmul (x y : Q) : s (x*y) = s x + s y ∧ u (x*y) = u x + u y := inj (by rw [← hsu,map_mul,hsu,hsu,h.toCore.U_mul])
  let χ : Q →* Z2 := { toFun x := .ofAdd (s x), map_one' := congrArg _ hone.1, map_mul' x y := congrArg _ (hmul x y).1 }
  let ψ : Q →* Z2 := { toFun x := .ofAdd (u x), map_one' := congrArg _ hone.2, map_mul' x y := congrArg _ (hmul x y).2 }
  obtain ⟨p,hp1,hp2⟩ := chi_all hp hr hx hS χ
  obtain ⟨q,hq1,hq2⟩ := chi_all hp hr hx hS ψ
  have hφ : φ = t.phiL hp hr h (p+16*q) := by
    rw [Typ.phiL,show (p+16*q)%16 = p by omega,show (p+16*q)/16%16 = q by omega,← hp2,← hq2]
    exact MonoidHom.ext fun x => hsu x
  subst hφ
  exact ⟨p+16*q,by omega,f,hA,⟨e⟩⟩

end Gruppen2048.Fifth.Sym
