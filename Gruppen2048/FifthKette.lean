module

public import Gruppen2048.FifthLabel

/-! Kette der fahnentreuen Paare zu einem Label; Wechsel des Labels. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext Descent State Fifth.Full
open scoped commutatorElement

variable {Q : Type} [Group Q] {rs : Code} {xs : List Q} {A : Type} [AddCommGroup A]
  (hp : PC.Presents rs xs) (hr : relAll rs = true) {t : Typ A} (h : t.Good)

/-- Wirkung zum Label y. -/
noncomputable def Typ.phiL (t : Typ A) (h : t.Good) (y : ℕ) : Q →* AddAut A := t.phi h.toCore (chi hp hr (y%16)) (chi hp hr (y/16%16))

theorem phiL_apply (y : ℕ) (x : Q) (a : A) : t.phiL hp hr h y x a = a + t.zs ((fn hp hr y x).1*t.ν a + (fn hp hr y x).2*t.μ a) := rfl

/-- Verträglichkeit in Labels. -/
theorem compat_iff (α : Q ≃* Q) (β : AddAut A) (y y' : ℕ) {b : ZMod 2} (hz : β t.z = t.z) (h1 : ∀ a, t.μ (β a) = t.μ a)
    (h2 : ∀ a, t.ν (β a) = t.ν a + b*t.μ a) :
    (∀ x a, β (t.phiL hp hr h y x a) = t.phiL hp hr h y' (α x) (β a)) ↔
      ∀ x, fn hp hr y' (α x) = ((fn hp hr y x).1,(fn hp hr y x).2+b*(fn hp hr y x).1) := by
  have hzs (c : ZMod 2) : β (t.zs c) = t.zs c := by rw [Typ.zs,map_nsmul,hz]
  have e (x : Q) (a : A) : β (t.phiL hp hr h y x a) = t.phiL hp hr h y' (α x) (β a) ↔
      (fn hp hr y x).1*t.ν a + (fn hp hr y x).2*t.μ a = (fn hp hr y' (α x)).1*(t.ν a + b*t.μ a) + (fn hp hr y' (α x)).2*t.μ a := by
    rw [phiL_apply,phiL_apply,map_add,hzs,h1,h2]
    exact ⟨fun hh => h.toCore.zs_inj (add_left_cancel hh),fun hh => by rw [hh]⟩
  refine forall_congr' fun x => ?_
  simp only [e]
  generalize fn hp hr y' (α x) = v
  generalize fn hp hr y x = w
  constructor
  · intro hh
    obtain ⟨n0,n1,n2⟩ := h.top
    obtain ⟨p0,p1,p2⟩ := h.mid
    have a1 := hh p0; have a2 := hh n0
    rw [p1,p2] at a1; rw [n1,n2] at a2
    revert a1 a2; clear hh e h2; revert v w b; decide +kernel
  · rintro rfl a
    generalize t.ν a = c; generalize t.μ a = d
    clear e h2; revert w b c d; decide +kernel

theorem lab_of_compat {α : Q ≃* Q} {β : AddAut A} {y y' : ℕ} (hc : ∀ x a, β (t.phiL hp hr h y x a) = t.phiL hp hr h y' (α x) (β a))
    (h1 : ∀ a, t.μ a = 0 ↔ t.μ (β a) = 0) (h2 : ∀ a, (t.μ a = 0 ∧ t.ν a = 0) ↔ (t.μ (β a) = 0 ∧ t.ν (β a) = 0)) :
    α • lab hp hr t.tw y = lab hp hr t.tw y' := by
  obtain ⟨hz,hμ,b,hν⟩ := flag_form h.toCore h.toCore β h1 h2
  have hf := (compat_iff hp hr h α β y y' hz hμ hν).mp hc
  have key (f u : Fn Q) : f = u ↔ (fun x => f (α x)) = fun x => u (α x) := by
    constructor
    · rintro rfl; rfl
    · intro hh; funext x; have := congrFun hh (α.symm x); simpa using this
  refine lab_ext fun f => ?_
  change (_ ∨ (_ ∧ _)) ↔ (_ ∨ (_ ∧ _))
  rw [key f (fn hp hr y'),key f (twist (fn hp hr y'))]
  rcases z2 b with rfl | rfl
  · have e1 : (fun x => fn hp hr y' (α x)) = fn hp hr y := by funext x; rw [hf]; simp
    have e2 : (fun x => twist (fn hp hr y') (α x)) = twist (fn hp hr y) := by funext x; simp only [twist,hf]; simp
    rw [e1,e2]
  · have ht : t.tw = true := by
      by_contra hn
      exact absurd (h.toCore.stiff (by simpa using hn) β hz hν) (by decide)
    have e1 : (fun x => fn hp hr y' (α x)) = twist (fn hp hr y) := by funext x; rw [hf,one_mul]; rfl
    have e2 : (fun x => twist (fn hp hr y') (α x)) = fn hp hr y := by
      rw [← twist_twist (fn hp hr y),← e1]; rfl
    rw [e1,e2,ht]; simp only [true_and]; exact or_comm

/-- Zum Übergang der Labels gehört eine fahnentreue Abbildung mit bekannter Matrix. -/
theorem compat_of_lab {α : Q ≃* Q} {y y' : ℕ} (hl : α • lab hp hr t.tw y = lab hp hr t.tw y') : ∃ β : AddAut A,
    (∀ x a, β (t.phiL hp hr h y x a) = t.phiL hp hr h y' (α x) (β a)) ∧ (∀ a, t.μ (β a) = t.μ a) ∧ (∃ b, ∀ a, t.ν (β a) = t.ν a + b*t.μ a) ∧
    (((fun x => fn hp hr y' (α x)) = fn hp hr y ∧ FitsOut t.E β.toAddMonoidHom (t.mat 0)) ∨
      ((fun x => fn hp hr y' (α x)) ≠ fn hp hr y ∧ FitsOut t.E β.toAddMonoidHom (t.mat 1))) := by
  have h1 : (α • lab hp hr t.tw y) (fn hp hr y') := by rw [hl]; exact .inl rfl
  by_cases h2 : (fun x => fn hp hr y' (α x)) = fn hp hr y
  · refine ⟨1,?_,fun _ => rfl,⟨0,fun a => by rw [zero_mul,add_zero]; rfl⟩,.inl ⟨h2,h.m0⟩⟩
    refine (compat_iff hp hr h α 1 y y' rfl (fun _ => rfl) (b := 0) fun a => by rw [zero_mul,add_zero]; rfl).mpr fun x => ?_
    rw [zero_mul,add_zero]; exact congrFun h2 x
  · obtain ⟨ht,h3⟩ := h1.resolve_left h2
    obtain ⟨β,b1,b2,b3⟩ := h.m1 ht
    have b2' (a : A) : t.ν (β a) = t.ν a + 1*t.μ a := by rw [one_mul]; exact b2 a
    have hz := (flag_form h.toCore h.toCore β (fun a => by rw [b1]) (fun a => by
      rw [b1,b2]; exact and_congr_right fun e => by rw [e,add_zero])).1
    refine ⟨β,(compat_iff hp hr h α β y y' hz b1 b2').mpr fun x => ?_,b1,⟨1,b2'⟩,.inr ⟨h2,b3⟩⟩
    rw [one_mul]; exact congrFun h3 x

theorem flag_iff {β : AddAut A} (h1 : ∀ a, t.μ (β a) = t.μ a) (h2 : ∃ b, ∀ a, t.ν (β a) = t.ν a + b*t.μ a) :
    (∀ a, t.μ a = 0 ↔ t.μ (β a) = 0) ∧ ∀ a, (t.μ a = 0 ∧ t.ν a = 0) ↔ (t.μ (β a) = 0 ∧ t.ν (β a) = 0) := by
  obtain ⟨b,h2⟩ := h2
  refine ⟨fun a => by rw [h1],fun a => ?_⟩
  rw [h1,h2]; exact and_congr_right fun e => by rw [e,mul_zero,add_zero]

/-! ### Kette -/

theorem cl_map {Γ Δ : Type} [Group Γ] [Group Δ] (f : Γ →* Δ) (l : List (Γ × ℕ)) :
    cl ((l.map fun x => (f x.1,x.2)).map Prod.fst) = (cl (l.map Prod.fst)).map f := by
  refine Eq.trans (congrArg Subgroup.closure (Set.ext fun x => ?_)) (MonoidHom.map_closure f _).symm
  simp only [Set.mem_image,Set.mem_setOf_eq,List.mem_map]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨a.1,⟨a,ha,rfl⟩,rfl⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,rfl⟩

theorem Prim.map' {Γ Δ : Type} [Group Γ] [Group Δ] (f : Γ →* Δ) : ∀ l : List (Γ × ℕ), Prim l → Prim (l.map fun x => (f x.1,x.2))
  | [],_ => trivial
  | (g,p)::l,⟨h1,h2,h3,h4⟩ => by
    have hc := cl_map f l
    refine ⟨Prim.map' f l h1,h2,?_,?_⟩
    · rw [hc]; exact ⟨_,h3,map_pow f g p⟩
    · rw [hc]
      rintro _ ⟨k,hk,rfl⟩
      obtain ⟨a,b⟩ := h4 k hk
      exact ⟨⟨_,a,by rw [map_mul,map_mul,map_inv]⟩,⟨_,b,by rw [map_mul,map_mul,map_inv]⟩⟩

/-- Kettenglieder: Umkehrbilder, Nummer der Matrix, Primzahl. -/
def turnsOf (y : ℕ) (s : List (List ℕ × ℕ)) : List (List ℕ × ℕ × ℕ) :=
  s.map (fun l => (l.1,bif Nat.beq (Sym.move l.1 y) y then 0 else 1,l.2)) ++ [(idE 8,2,2),(idE 8,3,2)]

def Fits3 (t : Typ A) (xs : List Q) {φ : Q →* AddAut A} (l : List ℕ × ℕ × ℕ) (g : pairs φ × ℕ) : Prop :=
  xs.map g.1.val.1.symm = l.1.map (PC.word xs) ∧ FitsOut t.E g.1.val.2.toAddMonoidHom (t.mat l.2.1) ∧ l.2.2 = g.2

theorem flag_chain (hx : rs.length = 8) (hS : series Q 1 = lastGens xs 4) {y : ℕ} (hy : y < 256) (hne : t.tw = true → ∃ x, (fn hp hr y x).1 = 1)
    (s : List (List ℕ × ℕ)) (ts : List ((Q ≃* Q) × ℕ)) (h1 : List.Forall₂ (fun e g => Im xs e.1 g.1 ∧ e.2 = g.2) s ts) (h2 : Prim ts)
    (h3 : cl (ts.map Prod.fst) = stab ⊤ (lab hp hr t.tw y)) :
    ∃ ps : List (pairs (t.phiL hp hr h y) × ℕ), List.Forall₂ (Fits3 t xs) (turnsOf y s) ps ∧ Prim ps ∧
      cl (ps.map Prod.fst) = Flag (t.phiL hp hr h y) t.μ t.ν := by
  set φ := t.phiL hp hr h y with hφ
  let F := Flag φ t.μ t.ν
  let π : F →* (Q ≃* Q) := (MonoidHom.fst _ _).comp ((pairs φ).subtype.comp F.subtype)
  -- Kernglieder
  have ker (u v : ZMod 2) : ((1 : Q ≃* Q),t.U h.toCore u v) ∈ pairs φ := by
    intro x a
    change t.U h.toCore u v (φ x a) = φ x (t.U h.toCore u v a)
    have : t.U h.toCore u v * φ x = φ x * t.U h.toCore u v := by
      change t.U h.toCore u v * t.U h.toCore _ _ = t.U h.toCore _ _ * _
      rw [h.toCore.U_mul,h.toCore.U_mul,add_comm u,add_comm v]
    exact DFunLike.congr_fun this a
  have kerF (u v : ZMod 2) : (⟨_,ker u v⟩ : pairs φ) ∈ F :=
    flag_iff (fun a => (h.toCore.U_keep u v a).1) ⟨0,fun a => by rw [zero_mul,add_zero]; exact (h.toCore.U_keep u v a).2⟩
  let κ (u v : ZMod 2) : F := ⟨⟨_,ker u v⟩,kerF u v⟩
  have κm (u v u' v' : ZMod 2) : κ u v * κ u' v' = κ (u+u') (v+v') :=
    Subtype.ext (Subtype.ext (Prod.ext rfl (h.toCore.U_mul u v u' v')))
  have κ0 : κ 0 0 = 1 := Subtype.ext (Subtype.ext (Prod.ext rfl h.toCore.U_zero))
  have two : ∀ u : ZMod 2, u + u = 0 := by decide
  have κc (u v u' v' : ZMod 2) : κ u v * κ u' v' * (κ u v)⁻¹ = κ u' v' := by
    rw [mul_inv_eq_iff_eq_mul,κm,κm,add_comm u,add_comm v]
  have κi (u v u' v' : ZMod 2) : (κ u v)⁻¹ * κ u' v' * κ u v = κ u' v' := by
    rw [mul_assoc,inv_mul_eq_iff_eq_mul,κm,κm,add_comm u,add_comm v]
  let ks : List (F × ℕ) := [(κ 1 0,2),(κ 0 1,2)]
  have hk0 : ∀ k ∈ cl ([(κ 0 1,2)].map (Prod.fst : F × ℕ → F)), ∃ v, k = κ 0 v := by
    intro k hk
    refine Subgroup.closure_induction (p := fun k _ => ∃ v, k = κ 0 v) ?_ ⟨0,κ0.symm⟩ ?_ ?_ hk
    · intro x hx; exact ⟨1,by simpa using hx⟩
    · rintro _ _ - - ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b,by rw [κm,add_zero]⟩
    · rintro _ - ⟨a,rfl⟩; exact ⟨a,by rw [inv_eq_iff_mul_eq_one,κm,two,two,κ0]⟩
  have hbot : cl (([] : List (F × ℕ)).map Prod.fst) = ⊥ := by simp [cl]
  have hks : Prim ks := by
    refine ⟨⟨trivial,Nat.prime_two,?_,?_⟩,Nat.prime_two,?_,?_⟩
    · rw [pow_two,κm,two,two,κ0]; exact one_mem _
    · intro k hk; rw [hbot,Subgroup.mem_bot] at hk; subst hk; simp
    · rw [pow_two,κm,two,two,κ0]; exact one_mem _
    · intro k hk
      obtain ⟨v,rfl⟩ := hk0 k hk
      rw [κc,κi]; exact ⟨hk,hk⟩
  have hker : cl (ks.map Prod.fst) = π.ker := by
    apply le_antisymm
    · refine (Subgroup.closure_le _).mpr ?_
      intro x hx
      simp only [ks,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Set.mem_setOf_eq] at hx
      rcases hx with rfl | rfl <;> rfl
    · intro g hg
      have hg1 : g.1.1.1 = 1 := hg
      obtain ⟨hz,hμ,b,hν⟩ := flag_form h.toCore h.toCore g.1.1.2 g.2.1 g.2.2
      have hc := (compat_iff hp hr h g.1.1.1 g.1.1.2 y y hz hμ hν).mp g.1.2
      have hb : b = 0 := by
        cases ht : t.tw
        · exact h.toCore.stiff ht _ hz hν
        · obtain ⟨x,hx⟩ := hne ht
          have := congrArg Prod.snd (hc x)
          rw [hg1] at this
          change (fn hp hr y x).2 = _ at this
          rw [hx,mul_one] at this
          exact (left_eq_add.mp this)
      obtain ⟨u,v,huv⟩ := h.toCore.isU g.1.1.2 hμ (fun a => by rw [hν,hb,zero_mul,add_zero])
      have : g = κ 1 0 ^ u.val * κ 0 1 ^ v.val := by
        have e : g = κ u v := Subtype.ext (Subtype.ext (Prod.ext hg1 huv))
        rw [e]
        rcases z2 u with rfl | rfl <;> rcases z2 v with rfl | rfl <;> simp [κ0,κm,ZMod.val_one]
      rw [this]
      exact mul_mem (pow_mem (Subgroup.subset_closure (by simp [ks])) _) (pow_mem (Subgroup.subset_closure (by simp [ks])) _)
  -- Lifts der Stabilisatorkette
  have lift : ∀ (s : List (List ℕ × ℕ)) (ts : List ((Q ≃* Q) × ℕ)), List.Forall₂ (fun e g => Im xs e.1 g.1 ∧ e.2 = g.2) s ts →
      (∀ g ∈ ts, g.1 • lab hp hr t.tw y = lab hp hr t.tw y) → ∃ ls : List (F × ℕ), (ls.map fun x => (π x.1,x.2)) = ts ∧
        List.Forall₂ (fun l (g : F × ℕ) => Fits3 t xs l (g.1.1,g.2)) (s.map fun l => (l.1,bif Nat.beq (Sym.move l.1 y) y then 0 else 1,l.2)) ls := by
    intro s ts hs
    induction hs with
    | nil => exact fun _ => ⟨[],rfl,.nil⟩
    | @cons e g s ts he _ ih =>
      intro hst
      obtain ⟨ls,l1,l2⟩ := ih fun g hg => hst g (List.mem_cons_of_mem _ hg)
      obtain ⟨β,b1,b2,b3,b4⟩ := compat_of_lab hp hr h (hst g List.mem_cons_self)
      let G : F := ⟨⟨(g.1,β),b1⟩,flag_iff b2 b3⟩
      refine ⟨(G,g.2)::ls,by rw [List.map_cons,l1]; rfl,.cons ⟨he.1,?_,he.2⟩ l2⟩
      have hm := fn_move hp hr he.1 hx hS y
      have hiff : (fun x => fn hp hr y (g.1 x)) = fn hp hr y ↔ Sym.move e.1 y = y := by
        have hl : Sym.move e.1 y < 256 := by
          have h1 := pull_lt e.1 (y%16); have h2 := pull_lt e.1 (y/16%16); rw [Sym.move]; omega
        constructor
        · intro hh
          refine fn_inj hp hr hl hy ?_
          rw [hm]; funext x
          have := congrFun hh (g.1.symm x)
          simp only [MulEquiv.apply_symm_apply] at this; exact this.symm
        · intro hh
          rw [hh] at hm; funext x
          have := congrFun hm (g.1 x)
          simpa using this
      change FitsOut t.E β.toAddMonoidHom (t.mat (bif Nat.beq (Sym.move e.1 y) y then 0 else 1))
      rcases b4 with ⟨c1,c2⟩ | ⟨c1,c2⟩
      · rw [Nat.beq_eq.mpr (hiff.mp c1)]; exact c2
      · have : Nat.beq (Sym.move e.1 y) y = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact fun q => c1 (hiff.mpr q)
        rw [this]; exact c2
  obtain ⟨ls,l1,l2⟩ := lift s ts h1 fun g hg => by
    have : g.1 ∈ cl (ts.map Prod.fst) := Subgroup.subset_closure (List.mem_map_of_mem hg)
    rw [h3] at this; exact this.2
  obtain ⟨c1,c2⟩ := State.Prim.lift π ks hks hker ls (by rw [l1]; exact h2)
  have hid : xs.map ((1 : Q ≃* Q)).symm = (idE 8).map (PC.word xs) := by
    have := Im.id hp; rw [hx] at this; exact this
  refine ⟨(ls++ks).map fun x => (F.subtype x.1,x.2),?_,Prim.map' F.subtype _ c1,?_⟩
  · rw [List.forall₂_map_right_iff,turnsOf]
    exact List.rel_append l2 (.cons ⟨hid,h.m2,rfl⟩ (.cons ⟨hid,h.m3,rfl⟩ .nil))
  · have hc := cl_map F.subtype (ls++ks)
    have htop : cl ((ls++ks).map Prod.fst) = ⊤ := by
      refine (Subgroup.eq_top_iff' _).mpr fun g => (c2 g).mpr ?_
      rw [l1,h3]
      exact ⟨trivial,lab_of_compat hp hr h g.1.2 g.2.1 g.2.2⟩
    rw [hc,htop,← MonoidHom.range_eq_map,Subgroup.range_subtype]

end Gruppen2048.Fifth.Sym
