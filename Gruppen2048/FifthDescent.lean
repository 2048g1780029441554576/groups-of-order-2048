module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Group

/-! Bahnen einer 2-Gruppe auf einem Modul durch Abstieg entlang einer stabilen Kette.
In jeder Schicht der Ordnung zwei bleibt der Stabilisator gleich (zwei Kinder) oder er schrumpft auf
Index zwei (ein Kind). Der Aufwand richtet sich nach der Zahl der Bahnen, nicht der Gruppenelemente. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Descent

variable {Γ M : Type} [Group Γ]

abbrev cl (l : List Γ) : Subgroup Γ := Subgroup.closure {x | x ∈ l}

/-- Jede Stufe hat höchstens den Index zwei. -/
def Half : List Γ → Prop
  | [] => True
  | g::l => Half l ∧ ∀ h ∈ cl (g::l), h ∈ cl l ∨ g⁻¹*h ∈ cl l

theorem cl_mono (g : Γ) (l : List Γ) : cl l ≤ cl (g::l) :=
  Subgroup.closure_mono fun _ h => List.mem_cons_of_mem _ h

theorem head_mem (g : Γ) (l : List Γ) : g ∈ cl (g::l) := Subgroup.subset_closure List.mem_cons_self

theorem cl_le {g : Γ} {l : List Γ} {H : Subgroup Γ} (hg : g ∈ H) (hl : cl l ≤ H) : cl (g::l) ≤ H :=
  (Subgroup.closure_le _).mpr fun x hx => by
    rcases List.mem_cons.mp hx with rfl | h
    · exact hg
    · exact hl (Subgroup.subset_closure h)

section Reduce

variable {E : Type} (s : E → Bool) (c : E → E → E)

/-- Untergruppe vom Index zwei: das tiefste verschiebende Element fällt weg und korrigiert die übrigen. -/
def red : List E → Option E × List E
  | [] => (none,[])
  | e::es =>
    match red es with
    | (none,l) => bif s e then (some e,l) else (none,e::l)
    | (some x,l) => (some x,(bif s e then c e x else e)::l)

theorem red_spec (R : E → Γ → Prop) (H K : Subgroup Γ)
    (hs : ∀ e g, R e g → g ∈ H → (s e = false ↔ g ∈ K))
    (hc : ∀ e g e' g', g ∈ H → g' ∈ H → R e g → R e' g' → R (c e e') (g*g'))
    (h2 : ∀ g ∈ H, ∀ h ∈ H, g ∉ K → h ∉ K → g*h ∈ K) :
    ∀ (es : List E) (gs : List Γ), List.Forall₂ R es gs → Half gs → cl gs ≤ H →
      ∃ gs', List.Forall₂ R (red s c es).2 gs' ∧ Half gs' ∧
        match (red s c es).1 with
        | none => gs' = gs ∧ cl gs ≤ K
        | some e => ∃ x, R e x ∧ x ∈ cl gs ∧ x ∉ K ∧ cl gs' = cl gs ⊓ K
  | [],[],_,_,_ => ⟨[],.nil,trivial,rfl,(Subgroup.closure_le _).mpr fun _ h => absurd h List.not_mem_nil⟩
  | e::es,g::gs,.cons hr hrs,hh,hH => by
    have hgH : g ∈ H := hH (head_mem g gs)
    have hsH := (cl_mono g gs).trans hH
    obtain ⟨gs1,h1,h3,h4⟩ := red_spec R H K hs hc h2 es gs hrs hh.1 hsH
    have hse := hs e g hr hgH
    -- gemeinsamer Schritt
    have step (y t : Γ) (ht : t ∈ cl gs) (hy : y = g*t) (hyK : y ∈ K) (hcl : cl gs1 = cl gs ⊓ K) :
        Half (y::gs1) ∧ cl (y::gs1) = cl (g::gs) ⊓ K := by
      have hyB : y ∈ cl (g::gs) := hy ▸ mul_mem (head_mem g gs) (cl_mono g gs ht)
      have hle : cl (y::gs1) ≤ cl (g::gs) ⊓ K := cl_le ⟨hyB,hyK⟩
        (hcl.le.trans (inf_le_inf_right K (cl_mono g gs)))
      have key : ∀ h ∈ cl (g::gs) ⊓ K, h ∈ cl gs1 ∨ y⁻¹*h ∈ cl gs1 := by
        rintro h ⟨hb,hk⟩
        rw [hcl]
        rcases hh.2 h hb with h5 | h5
        · exact .inl ⟨h5,hk⟩
        · refine .inr ⟨?_,K.mul_mem (K.inv_mem hyK) hk⟩
          have : y⁻¹*h = t⁻¹*(g⁻¹*h) := by rw [hy]; group
          rw [this]; exact (cl gs).mul_mem ((cl gs).inv_mem ht) h5
      refine ⟨⟨h3,fun h hm => key h (hle hm)⟩,le_antisymm hle fun h hm => ?_⟩
      rcases key h hm with h5 | h5
      · exact cl_mono y gs1 h5
      · have := mul_mem (head_mem y gs1) (cl_mono y gs1 h5)
        rwa [mul_inv_cancel_left] at this
    rw [red]
    rcases hq : red s c es with ⟨_ | x,l⟩
    · rw [hq] at h1 h4
      obtain ⟨rfl,h4⟩ := h4
      cases he : s e
      · have hgK := hse.mp he
        exact ⟨g::gs1,.cons hr h1,⟨h3,hh.2⟩,rfl,cl_le hgK h4⟩
      · have hgK : g ∉ K := fun h => by rw [hse.mpr h] at he; exact Bool.false_ne_true he
        refine ⟨gs1,h1,h3,g,hr,head_mem g gs1,hgK,le_antisymm (le_inf (cl_mono g gs1) h4) ?_⟩
        rintro h ⟨hb,hk⟩
        rcases hh.2 h hb with h5 | h5
        · exact h5
        · refine absurd ?_ hgK
          have := K.mul_mem hk (K.inv_mem (h4 h5))
          have e1 : h*(g⁻¹*h)⁻¹ = g := by group
          rwa [e1] at this
    · rw [hq] at h1 h4
      obtain ⟨z,hz,hzm,hzK,hcl⟩ := h4
      cases he : s e
      · obtain ⟨h5,h6⟩ := step g 1 (one_mem _) (mul_one g).symm (hse.mp he) hcl
        exact ⟨g::gs1,.cons hr h1,h5,z,hz,cl_mono g gs hzm,hzK,h6⟩
      · have hgK : g ∉ K := fun h => by rw [hse.mpr h] at he; exact Bool.false_ne_true he
        obtain ⟨h5,h6⟩ := step (g*z) z hzm rfl (h2 g hgH z (hsH hzm) hgK hzK) hcl
        exact ⟨(g*z)::gs1,.cons (hc _ _ _ _ hgH (hsH hzm) hr hz) h1,h5,z,hz,cl_mono g gs hzm,hzK,h6⟩

end Reduce

/-! ### Bahnen auf Teilmengen -/

variable [AddCommGroup M] [DistribMulAction Γ M]

/-- S zerfällt unter H in genau n Bahnen. -/
def Count (H : Subgroup Γ) (S : Set M) (n : ℕ) : Prop :=
  ∃ l : List M, l.length = n ∧ (∀ x ∈ l, x ∈ S) ∧ l.Pairwise (fun x y => ∀ g ∈ H, g•x ≠ y) ∧
    ∀ y ∈ S, ∃ x ∈ l, ∃ g ∈ H, g•x = y

theorem Count.empty (H : Subgroup Γ) {S : Set M} (h : ∀ x, x ∉ S) : Count H S 0 :=
  ⟨[],rfl,fun _ h => absurd h List.not_mem_nil,.nil,fun y hy => absurd hy (h y)⟩

theorem Count.single (H : Subgroup Γ) {S : Set M} (m : M) (h : ∀ x, x ∈ S ↔ x = m) : Count H S 1 :=
  ⟨[m],rfl,fun x hx => (h x).mpr (List.mem_singleton.mp hx),List.pairwise_singleton _ _,
    fun y hy => ⟨m,List.mem_singleton_self m,1,one_mem _,by rw [one_smul,(h y).mp hy]⟩⟩

theorem Count.union {H : Subgroup Γ} {S S₁ S₂ : Set M} {a b : ℕ} (h₁ : Count H S₁ a) (h₂ : Count H S₂ b)
    (hu : ∀ x, x ∈ S ↔ x ∈ S₁ ∨ x ∈ S₂) (hd : ∀ x ∈ S₁, x ∉ S₂) (hs : ∀ g ∈ H, ∀ x ∈ S₁, g•x ∈ S₁) :
    Count H S (a+b) := by
  obtain ⟨l₁,rfl,m₁,p₁,c₁⟩ := h₁
  obtain ⟨l₂,rfl,m₂,p₂,c₂⟩ := h₂
  refine ⟨l₁++l₂,List.length_append,fun x hx => (hu x).mpr ((List.mem_append.mp hx).imp (m₁ x) (m₂ x)),
    List.pairwise_append.mpr ⟨p₁,p₂,fun x hx y hy g hg he => hd _ (hs g hg x (m₁ x hx)) (he ▸ m₂ y hy)⟩,?_⟩
  intro y hy
  rcases (hu y).mp hy with h | h
  · obtain ⟨x,hx,h⟩ := c₁ y h; exact ⟨x,List.mem_append_left _ hx,h⟩
  · obtain ⟨x,hx,h⟩ := c₂ y h; exact ⟨x,List.mem_append_right _ hx,h⟩

theorem Count.shrink {H K : Subgroup Γ} {S S₁ : Set M} {n : ℕ} (h : Count (H ⊓ K) S₁ n) (hsub : S₁ ⊆ S)
    (hK : ∀ g ∈ H, ∀ x ∈ S₁, g•x ∈ S₁ → g ∈ K) (hcov : ∀ y ∈ S, ∃ x ∈ S₁, ∃ g ∈ H, g•x = y) :
    Count H S n := by
  obtain ⟨l,hl,hm,hp,hc⟩ := h
  refine ⟨l,hl,fun x hx => hsub (hm x hx),?_,?_⟩
  · refine hp.imp_of_mem fun {x y} hx hy h g hg he => h g ⟨hg,hK g hg x (hm x hx) (he ▸ hm y hy)⟩ he
  · intro y hy
    obtain ⟨z,hz,g,hg,rfl⟩ := hcov y hy
    obtain ⟨x,hx,k,hk,rfl⟩ := hc z hz
    exact ⟨x,hx,g*k,mul_mem hg hk.1,mul_smul g k x⟩

theorem Count.orbits {S : Set M} {n : ℕ} (h : Count (⊤ : Subgroup Γ) S n) (r : Setoid S)
    (hr : ∀ x y : S, r x y ↔ ∃ g : Γ, g • (x : M) = y) : Nat.card (Quotient r) = n := by
  obtain ⟨l,rfl,hm,hp,hc⟩ := h
  let F : Fin l.length → Quotient r := fun i => Quotient.mk r ⟨l[i],hm _ (List.getElem_mem _)⟩
  have hF : Function.Bijective F := by
    constructor
    · have key : ∀ i j : Fin l.length, i < j → F i ≠ F j := by
        intro i j hij h
        obtain ⟨g,hg⟩ := (hr _ _).mp (Quotient.exact h)
        exact List.pairwise_iff_getElem.mp hp i j i.isLt j.isLt hij g (Subgroup.mem_top g) hg
      intro i j h
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact absurd h (key i j h1)
      · exact h1
      · exact absurd h.symm (key j i h1)
    · intro z
      obtain ⟨y,rfl⟩ := Quotient.exists_rep z
      obtain ⟨x,hx,g,-,hg⟩ := hc y y.2
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨i,hi⟩,Quotient.sound ((hr _ _).mpr ⟨g,hg⟩)⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hF),Nat.card_eq_fintype_card,Fintype.card_fin]

/-! ### Kette -/

/-- Stabile Kette mit Schichten der Ordnung höchstens zwei. -/
structure Flag (Γ : Type) {M : Type} [Group Γ] [AddCommGroup M] [DistribMulAction Γ M]
    (F : ℕ → AddSubgroup M) (f : ℕ → M) : Prop where
  step : ∀ L, F (L+1) ≤ F L
  mem : ∀ L, f L ∈ F L
  out : ∀ L, f L ∈ F (L+1) → F L ≤ F (L+1)
  dich : ∀ L, ∀ u ∈ F L, u ∈ F (L+1) ∨ u - f L ∈ F (L+1)
  stab : ∀ (g : Γ) L, ∀ u ∈ F L, g•u ∈ F L

variable {F : ℕ → AddSubgroup M} {f : ℕ → M}

theorem Flag.pair (h : Flag Γ F f) {L : ℕ} {u v : M} (hu : u ∈ F L) (hv : v ∈ F L)
    (hu' : u ∉ F (L+1)) (hv' : v ∉ F (L+1)) : u - v ∈ F (L+1) := by
  have h1 := (h.dich L u hu).resolve_left hu'
  have h2 := (h.dich L v hv).resolve_left hv'
  have := sub_mem h1 h2
  rwa [sub_sub_sub_cancel_right] at this

theorem Flag.add (h : Flag Γ F f) {L : ℕ} {u v : M} (hu : u ∈ F L) (hv : v ∈ F L)
    (hu' : u ∉ F (L+1)) (hv' : v ∉ F (L+1)) : u + v ∈ F (L+1) := by
  have := h.pair hu (neg_mem hv) hu' (fun hn => hv' (by simpa using neg_mem hn))
  rwa [sub_neg_eq_add] at this

/-- Stabilisator der Nebenklasse m + F L. -/
def Flag.fix (h : Flag Γ F f) (L : ℕ) (m : M) : Subgroup Γ where
  carrier := {g | g•m - m ∈ F L}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have : (a*b)•m - m = a•(b•m - m) + (a•m - m) := by rw [mul_smul,smul_sub]; abel
    change _ ∈ F L
    rw [this]; exact add_mem (h.stab a L _ hb) ha
  inv_mem' {a} ha := by
    have : a⁻¹•m - m = -(a⁻¹•(a•m - m)) := by rw [smul_sub,inv_smul_smul]; abel
    change _ ∈ F L
    rw [this]; exact neg_mem (h.stab _ L _ ha)

theorem Flag.fix_two (h : Flag Γ F f) {L : ℕ} {m : M} {a b : Γ} (ha : a ∈ h.fix L m) (hb : b ∈ h.fix L m)
    (ha' : a ∉ h.fix (L+1) m) (hb' : b ∉ h.fix (L+1) m) : a*b ∈ h.fix (L+1) m := by
  have e : (a*b)•m - m = a•(b•m - m) + (a•m - m) := by rw [mul_smul,smul_sub]; abel
  change _ ∈ F (L+1)
  rw [e]
  refine h.add (h.stab a L _ hb) ha (fun hn => hb' ?_) ha'
  have := h.stab a⁻¹ (L+1) _ hn
  rwa [inv_smul_smul] at this

/-- Zulässige Elemente von m + F L. -/
def block (F : ℕ → AddSubgroup M) (Q : M → Prop) (L : ℕ) (m : M) : Set M := {y | y - m ∈ F L ∧ Q y}

theorem Flag.block_smul (h : Flag Γ F f) {Q : M → Prop} (hQ : ∀ (g : Γ) y, Q (g•y) ↔ Q y) {L : ℕ} {m : M} {g : Γ}
    (hg : g ∈ h.fix L m) {y : M} (hy : y ∈ block F Q L m) : g•y ∈ block F Q L m := by
  refine ⟨?_,(hQ g y).mpr hy.2⟩
  have : g•y - m = g•(y-m) + (g•m - m) := by rw [smul_sub]; abel
  rw [this]; exact add_mem (h.stab g L _ hy.1) hg

theorem Flag.split (h : Flag Γ F f) {Q : M → Prop} (hQ : ∀ (g : Γ) y, Q (g•y) ↔ Q y) {H : Subgroup Γ} {L : ℕ}
    {m : M} {a b : ℕ} (hH : H ≤ h.fix (L+1) m) (hf : f L ∉ F (L+1))
    (h₁ : Count H (block F Q (L+1) m) a) (h₂ : Count H (block F Q (L+1) (m + f L)) b) :
    Count H (block F Q L m) (a+b) := by
  refine h₁.union h₂ (fun x => ?_) (fun x hx hx' => hf ?_) fun g hg x hx => h.block_smul hQ (hH hg) hx
  · constructor
    · rintro ⟨h1,h2⟩
      rcases h.dich L _ h1 with h3 | h3
      · exact .inl ⟨h3,h2⟩
      · exact .inr ⟨by rwa [← sub_sub],h2⟩
    · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
      · exact ⟨h.step L h1,h2⟩
      · refine ⟨?_,h2⟩
        have := add_mem (h.step L h1) (h.mem L)
        rwa [← sub_sub,sub_add_cancel] at this
  · have := sub_mem hx.1 hx'.1
    rwa [sub_sub_sub_cancel_left,add_sub_cancel_left] at this

theorem Flag.swap (h : Flag Γ F f) {Q : M → Prop} (hQ : ∀ (g : Γ) y, Q (g•y) ↔ Q y) {H : Subgroup Γ} {L : ℕ}
    {m : M} {a : ℕ} (hH : H ≤ h.fix L m) {x : Γ} (hx : x ∈ H) (hx' : x ∉ h.fix (L+1) m)
    (h₁ : Count (H ⊓ h.fix (L+1) m) (block F Q (L+1) m) a) : Count H (block F Q L m) a := by
  refine h₁.shrink (fun y hy => ⟨h.step L hy.1,hy.2⟩) (fun g hg y hy hgy => ?_) fun y hy => ?_
  · change g•m - m ∈ F (L+1)
    have : g•m - m = (g•y - m) - g•(y-m) := by rw [smul_sub]; abel
    rw [this]; exact sub_mem hgy.1 (h.stab g _ _ hy.1)
  · by_cases hy' : y - m ∈ F (L+1)
    · exact ⟨y,⟨hy',hy.2⟩,1,one_mem _,one_smul _ y⟩
    · have hi := inv_mem hx
      have h1 := h.block_smul hQ (hH hi) hy
      refine ⟨x⁻¹•y,⟨?_,h1.2⟩,x,hx,smul_inv_smul x y⟩
      have e : x⁻¹•y - m = x⁻¹•(y - m) + (x⁻¹•m - m) := by rw [smul_sub]; abel
      rw [e]
      refine h.add (h.stab _ L _ hy.1) (hH hi) (fun hn => hy' ?_) (fun hn => hx' ?_)
      · have := h.stab x (L+1) _ hn; rwa [smul_inv_smul] at this
      · have := inv_mem (show x⁻¹ ∈ h.fix (L+1) m from hn); rwa [inv_inv] at this

end Gruppen2048.Fifth.Descent
