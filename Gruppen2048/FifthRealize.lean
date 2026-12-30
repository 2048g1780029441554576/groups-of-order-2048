module

public import Gruppen2048.FifthLinear
public import Gruppen2048.PcValid

/-! Kozykel mit vorgegebenen Relatorwerten aus einem geprüften Pc-Code der Erweiterungsgruppe. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

open PC Ext

section Abstract

variable {Q A G : Type} [Group Q] [AddCommGroup A] [Group G] {φ : Q →* AddAut A} {rs : Code} {xs : List Q}

theorem word_act (ι : Multiplicative A →* G) : ∀ (xs : List Q) (ys : List G), ys.length = xs.length →
    (∀ i (h : i < ys.length) (h' : i < xs.length) a, ys[i] * ι (.ofAdd a) = ι (.ofAdd (φ xs[i] a)) * ys[i]) →
    ∀ m a, PC.word ys m * ι (.ofAdd a) = ι (.ofAdd (φ (PC.word xs m) a)) * PC.word ys m
  | [],[],_,_,m,a => by simp [PC.word]
  | x::xs,y::ys,hl,h,m,a => by
    have ih := word_act ι xs ys (Nat.succ.inj hl)
      (fun i h1 h2 a => h (i+1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2) a)
    rw [word_bit,word_bit]
    cases m.testBit 0
    · simpa using ih (m >>> 1) a
    · simp only [ite_true]
      have h0 := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) a
      simp only [List.getElem_cons_zero] at h0
      rw [mul_assoc,h0,← mul_assoc,ih,mul_assoc,map_mul]; rfl
  | [],_::_,h,_,_,_ => by cases h
  | _::_,[],h,_,_,_ => by cases h

/-- Eine Gruppe mit Kern A, Quotient Q und bekannten Relatorwerten liefert einen normalen Kozykel. -/
theorem realize (hb : Bounded rs) (hp : PC.Presents rs xs) (p : G →* Q) (ι : Multiplicative A →* G)
    (hι : Function.Injective ι) (hk : ∀ g, p g = 1 → ∃ a, ι (.ofAdd a) = g) (hpι : ∀ a, p (ι a) = 1)
    (ys : List G) (hy : ys.map p = xs)
    (hact : ∀ i (h : i < ys.length) (h' : i < xs.length) a, ys[i] * ι (.ofAdd a) = ι (.ofAdd (φ xs[i] a)) * ys[i])
    (v : ℕ → A) (hr : ∀ j (h : j < (relators rs ys).length), (relators rs ys)[j] = ι (.ofAdd (v j))) :
    ∃ f : cocycles φ, Normal rs.length xs f ∧ ∀ j < (relators rs ys).length, tl rs xs f j = v j := by
  have hyl : ys.length = xs.length := by rw [← hy,List.length_map]
  let s (x : Q) : G := PC.word ys (hp.indexEquiv.symm x).val
  have hs (m : ℕ) (hm : m < 2^rs.length) : s (PC.word xs m) = PC.word ys m := by
    have : hp.indexEquiv.symm (PC.word xs m) = ⟨m,hm⟩ := by
      rw [Equiv.symm_apply_eq,PC.Presents.indexEquiv_apply]
    simp only [s,this]
  have hps (x : Q) : p (s x) = x := by
    have h1 := PC.word_map p ys (hp.indexEquiv.symm x).val
    rw [hy] at h1
    rw [show p (s x) = _ from h1.symm,← PC.Presents.indexEquiv_apply hp,Equiv.apply_symm_apply]
  have hs1 : s 1 = 1 := by
    have := hs 0 (Nat.two_pow_pos _)
    rwa [PC.word_zero,PC.word_zero] at this
  have hsa (x : Q) (a : A) : s x * ι (.ofAdd a) = ι (.ofAdd (φ x a)) * s x := by
    have h := word_act (φ := φ) ι xs ys hyl hact (hp.indexEquiv.symm x).val a
    have e : PC.word xs (hp.indexEquiv.symm x).val = x := by
      rw [← PC.Presents.indexEquiv_apply hp,Equiv.apply_symm_apply]
    rwa [e] at h
  have hex (x y : Q) : ∃ a, ι (.ofAdd a) * s (x*y) = s x * s y := by
    obtain ⟨a,ha⟩ := hk (s x * s y * (s (x*y))⁻¹) (by simp [hps])
    exact ⟨a,by rw [ha,inv_mul_cancel_right]⟩
  choose f hf using hex
  have inj {a b : A} (h : ι (.ofAdd a) = ι (.ofAdd b)) : a = b := congrArg Multiplicative.toAdd (hι h)
  have hfc : f ∈ cocycles φ := by
    refine ⟨fun x => inj ?_,fun x => inj ?_,fun x y z => inj ?_⟩
    · have h := hf 1 x
      rw [one_mul,hs1,one_mul] at h
      rw [ofAdd_zero,map_one]; exact mul_eq_right.mp h
    · have h := hf x 1
      rw [mul_one,hs1,mul_one] at h
      rw [ofAdd_zero,map_one]; exact mul_eq_right.mp h
    · apply mul_right_cancel (b := s (x*y*z))
      simp only [ofAdd_add,map_mul]
      first
        | rw [mul_assoc,hf,← mul_assoc,hf,mul_assoc x y z,mul_assoc,hf,← mul_assoc,← hsa,mul_assoc,mul_assoc,hf]
        | (have e1 : ι (.ofAdd (f x y)) * s (x*y) * s z = s x * s y * s z := by rw [hf]
           have e2 : s x * (ι (.ofAdd (f y z)) * s (y*z)) = s x * s y * s z := by rw [hf,mul_assoc]
           rw [← mul_assoc,hsa] at e2
           rw [mul_assoc,← hf] at e1
           rw [mul_assoc,← hf,← mul_assoc x y z] at e2
           simp only [← mul_assoc] at e1 e2 ⊢
           first | rw [e1,e2] | rw [e2,e1])
  let F : cocycles φ := ⟨f,hfc⟩
  let e : Ext F →* G := {
    toFun u := ι (.ofAdd u.a) * s u.x
    map_one' := by
      change ι (.ofAdd 0) * s 1 = 1
      rw [ofAdd_zero,map_one,hs1,one_mul]
    map_mul' u w := by
      change ι (.ofAdd (u.a + φ u.x w.a + f u.x w.x)) * s (u.x*w.x) = _
      rw [ofAdd_add,ofAdd_add,map_mul,map_mul,mul_assoc,hf,mul_assoc,← mul_assoc (ι (.ofAdd (φ u.x w.a))),← hsa]
      simp only [mul_assoc] }
  have he : Function.Injective e := by
    intro u w h
    have h1 := congrArg p h
    have h2 (u : Ext F) : p (e u) = u.x := by
      change p (ι _ * s _) = _
      rw [map_mul,hpι,one_mul,hps]
    rw [h2,h2] at h1
    refine Ext.ext (inj ?_) h1
    have h3 : ι (.ofAdd u.a) * s u.x = ι (.ofAdd w.a) * s w.x := h
    rw [h1] at h3; exact mul_right_cancel h3
  have hes (x : Q) : e (sec F x) = s x := by
    change ι (.ofAdd 0) * s x = _
    rw [ofAdd_zero,map_one,one_mul]
  have hlist : (xs.map (sec F)).map e = ys := by
    rw [List.map_map]
    apply List.ext_getElem (by simp [hyl])
    intro i h1 h2
    have h3 : i < xs.length := by simpa using h1
    have h4 : i < rs.length := Relations.length hp.rels ▸ h3
    simp only [List.getElem_map,Function.comp_apply]
    rw [hes,← PC.word_single xs i h3,hs _ (Nat.pow_lt_pow_right one_lt_two h4),PC.word_single ys i h2]
  refine ⟨F,fun m hm => he ?_,fun j hj => ?_⟩
  · rw [hes,hs m hm,← PC.word_map,hlist]
  · have h1 := relators_map e rs (xs.map (sec F))
    rw [hlist] at h1
    have hj' : j < (relators rs (xs.map (sec F))).length := by rw [h1,List.length_map] at hj; exact hj
    have hone : ∀ w ∈ relators rs xs, w = 1 := (relations_iff rs xs hb (Relations.length hp.rels)).mp hp.rels
    have h2 := relator_inc rs F (xs.map fun x => (0,x)) (by rw [snd_list]; exact hone) j (by rw [sec_list]; exact hj')
    simp only [sec_list] at h2
    have h3 := hr j hj
    have h4 : (relators rs ys)[j] = e ((relators rs (xs.map (sec F)))[j]) := by
      have := congrArg (fun l => l[j]?) h1
      simpa [hj,hj'] using this
    rw [h4,h2] at h3
    have h5 : ι (.ofAdd (tlc rs F (xs.map fun x => (0,x)) j)) * s 1 = ι (.ofAdd (v j)) := h3
    rw [hs1,mul_one] at h5
    exact inj h5

end Abstract

/-! ### Der Pc-Code der Erweiterung -/

/-- Relatorwerte auf Codes geprüft; `c` codiert den Kern. -/
def tailsOk {A : Type} (f : ℕ → ℕ → ℕ) (c : A → ℕ) (v : ℕ → A) : Code → List ℕ → ℕ → Bool
  | [],_,_ => true
  | _::_,[],_ => true
  | r::rs,y::ys,k => (f y y == f (c (v k)) (eval f ys r.sq)) &&
      ((List.zipWith (fun z m => (f y z,f (eval f ys m) y)) ys r.images).mapIdx fun i p => p.1 == f (c (v (k+1+i))) p.2).all id &&
      tailsOk f c v rs ys (k+1+(List.zipWith (fun z m => (f y z,f (eval f ys m) y)) ys r.images).length)

theorem tails_ok {A G : Type} [Group G] {RS : Code} {zs : List G} (h : Relations RS zs) (c : A → ℕ) (v : ℕ → A) :
    ∀ (rs : Code) (ys : List ℕ) (k : ℕ), tailsOk (PC.mul RS) c v rs ys k = true →
      ∀ j (hj : j < (relators rs (ys.map (PC.word zs))).length),
        (relators rs (ys.map (PC.word zs)))[j] = PC.word zs (c (v (k+j)))
  | [],_,_,_,j,hj => by simp [relators] at hj
  | _::_,[],_,_,j,hj => by simp [relators] at hj
  | r::rs,y::ys,k,hc,j,hj => by
    rw [tailsOk,Bool.and_eq_true,Bool.and_eq_true] at hc
    obtain ⟨⟨h1,h2⟩,h3⟩ := hc
    have ih := tails_ok h c v rs ys _ h3
    simp only [List.map_cons,relators]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero,add_zero]
      rw [mul_inv_eq_iff_eq_mul,← h.word_eval,← h.word_mul,pow_two,← h.word_mul,beq_iff_eq.mp h1]
    | succ j =>
      simp only [List.getElem_cons_succ]
      set L := List.zipWith (fun z m => (PC.mul RS y z,PC.mul RS (eval (PC.mul RS) ys m) y)) ys r.images with hL
      have hlen : (List.zipWith (fun z m => PC.word zs y * z * (PC.word zs y)⁻¹ * (PC.word (ys.map (PC.word zs)) m)⁻¹)
          (ys.map (PC.word zs)) r.images).length = L.length := by simp [hL]
      by_cases hjl : j < L.length
      · rw [List.getElem_append_left (by rw [hlen]; exact hjl)]
        have hjy : j < ys.length := by simp [hL] at hjl; omega
        have hjr : j < r.images.length := by simp [hL] at hjl; omega
        have h4 := List.all_eq_true.mp h2 (L[j].1 == PC.mul RS (c (v (k+1+j))) L[j].2)
          (List.mem_iff_getElem.mpr ⟨j,by simpa using hjl,by simp⟩)
        simp only [id_eq,beq_iff_eq,hL,List.getElem_zipWith] at h4
        have h5 := congrArg (PC.word zs) h4
        rw [h.word_mul,h.word_mul,h.word_mul,h.word_eval] at h5
        simp only [List.getElem_zipWith,List.getElem_map]
        rw [mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul,h5,show k+(j+1) = k+1+j by omega,mul_assoc]
      · have hj2 : j - L.length < (relators rs (ys.map (PC.word zs))).length := by
          simp only [List.map_cons,relators,List.length_cons,List.length_append,hlen] at hj; omega
        rw [List.getElem_append_right (by rw [hlen]; omega)]
        have h4 := ih (j-L.length) hj2
        have e : k+1+L.length+(j-L.length) = k+(j+1) := by omega
        rw [e] at h4
        rw [← h4]
        congr 1
        rw [hlen]

end Gruppen2048.Fifth
