module

public import Gruppen2048.FifthExact
public import Gruppen2048.FifthCount

/-! Zulässigkeit einheitlich für alle drei Modultypen N₀ (ℤ/4×ℤ/2 zyklisch, ℤ/4×ℤ/2 flach, 𝔽₂³).
μ : N₀ → N₀/P₃ und ν : P₃ → P₃/P₄ sind Funktionale nach ℤ/2. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

open Ext LastPair ThirdSingle Chain
open scoped commutatorElement

variable {A : Type} [AddCommGroup A] {Q : Type} [Group Q] {φ : Q →* AddAut A}

/-- Modulseitige Bedingungen; P₃ = ker μ, P₄ = ker μ ∩ ker ν. -/
structure Tri (φ : Q →* AddAut A) (μ ν : A →+ ZMod 2) : Prop where
  outer : ∃ a, μ a ≠ 0
  inner : ∃ a, μ a = 0 ∧ ν a ≠ 0
  act : ∀ x a, μ (φ x a - a) = 0 ∧ ν (φ x a - a) = 0
  dbl : ∀ a, ν (a+a) = 0
  fix : ∀ z, μ z = 0 → ν z = 0 → z + z = 0 ∧ ∀ x, φ x z = z
  gen : ∀ l, μ l = 0 → ν l ≠ 0 → ∀ z, μ z = 0 → ν z = 0 → z = 0 ∨ z = l + l ∨ ∃ x, z = φ x l - l

/-- Bild von A in der Erweiterung. -/
def img (f : cocycles φ) (P : A → Prop) (h0 : P 0) (ha : ∀ a b, P a → P b → P (a+b)) (hn : ∀ a, P a → P (-a)) : Subgroup (Ext f) where
  carrier := {u | u.x = 1 ∧ P u.a}
  one_mem' := ⟨rfl,h0⟩
  mul_mem' := by
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨h1,h2⟩ ⟨h3,h4⟩
    dsimp only at h1 h3; subst h1; subst h3
    refine ⟨one_mul _,?_⟩
    change P (a + φ 1 b + f.val 1 1)
    rw [f.2.1,add_zero,map_one]; exact ha _ _ h2 h4
  inv_mem' := by
    rintro ⟨a,x⟩ ⟨h1,h2⟩
    dsimp only at h1; subst h1
    refine ⟨inv_one,?_⟩
    change P (-(φ (1:Q)⁻¹ a) - f.val (1:Q)⁻¹ 1)
    rw [inv_one,f.2.1,sub_zero,map_one]; exact hn _ h2

def third (f : cocycles φ) (μ : A →+ ZMod 2) : Subgroup (Ext f) := img f (fun a => μ a = 0) (map_zero _)
  (fun a b h h' => by rw [map_add,h,h',add_zero]) fun a h => by rw [map_neg,h,neg_zero]
def fourth (f : cocycles φ) (μ ν : A →+ ZMod 2) : Subgroup (Ext f) := img f (fun a => μ a = 0 ∧ ν a = 0) ⟨map_zero _,map_zero _⟩
  (fun a b h h' => by rw [map_add,map_add,h.1,h'.1,h.2,h'.2,add_zero]; exact ⟨rfl,rfl⟩)
  fun a h => by rw [map_neg,map_neg,h.1,h.2,neg_zero]; exact ⟨rfl,rfl⟩

/-- Die Erweiterung hat P₂ ⊇ N₀, P₃ = ker μ, P₄ = ker μ ∩ ker ν. -/
structure Adm (f : cocycles φ) (μ ν : A →+ ZMod 2) : Prop where
  two : (proj f).ker ≤ series (Ext f) 2
  three : series (Ext f) 3 = third f μ
  four : series (Ext f) 4 = fourth f μ ν

theorem proj_onto (f : cocycles φ) : Function.Surjective (proj f) := fun x => ⟨sec f x,rfl⟩

theorem inc_conj (f : cocycles φ) (g : Ext f) (a : A) : g * incHom f (.ofAdd a) * g⁻¹ = incHom f (.ofAdd (φ g.x a)) := by
  rw [mul_inv_eq_iff_eq_mul]; exact Fifth.sec_inc f g.a g.x a

theorem inc_br (f : cocycles φ) (g : Ext f) (a : A) : ⁅g,incHom f (.ofAdd a)⁆ = incHom f (.ofAdd (φ g.x a - a)) := by
  rw [commutatorElement_def,inc_conj,← map_inv,← map_mul,sub_eq_add_neg]; rfl

theorem inc_br' (f : cocycles φ) (g : Ext f) (a : A) : ⁅incHom f (.ofAdd a),g⁆ = incHom f (.ofAdd (-(φ g.x a - a))) := by
  rw [← commutatorElement_inv,inc_br,← map_inv]; rfl

theorem inc_inc (f : cocycles φ) (a b : A) : incHom f (.ofAdd a) * incHom f (.ofAdd b) = incHom f (.ofAdd (a+b)) := by
  rw [← map_mul]; rfl

theorem eq_inc (f : cocycles φ) {u : Ext f} (h : u.x = 1) : u = incHom f (.ofAdd u.a) := Ext.ext rfl h

theorem inc_third (f : cocycles φ) (μ : A →+ ZMod 2) (a : A) : incHom f (.ofAdd a) ∈ third f μ ↔ μ a = 0 := ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
theorem inc_fourth (f : cocycles φ) (μ ν : A →+ ZMod 2) (a : A) : incHom f (.ofAdd a) ∈ fourth f μ ν ↔ μ a = 0 ∧ ν a = 0 :=
  ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

theorem zcase (x : ZMod 2) (h : x ≠ 0) : x = 1 := by revert x; decide

variable {μ ν : A →+ ZMod 2}

theorem Tri.dblμ (_ : Tri φ μ ν) (a : A) : μ (a+a) = 0 := by rw [map_add]; generalize μ a = x; revert x; decide

section

variable (T : Tri φ μ ν) (f : cocycles φ)
include T

theorem third_normal : (third f μ).Normal := ⟨by
  rintro u ⟨h1,h2⟩ g
  rw [eq_inc f h1,inc_conj,inc_third]
  have := (T.act g.x u.a).1
  rwa [map_sub,h2,sub_zero] at this⟩

theorem fourth_normal : (fourth f μ ν).Normal := ⟨by
  rintro u ⟨h1,h2,h3⟩ g
  rw [eq_inc f h1,inc_conj,(T.fix _ h2 h3).2,inc_fourth]; exact ⟨h2,h3⟩⟩

/-- Kommutatoren und Quadrate mit Elementen von A liegen in P₄. -/
theorem br_four (g u : Ext f) (hu : u.x = 1) : ⁅g,u⁆ ∈ fourth f μ ν := by
  rw [eq_inc f hu,inc_br,inc_fourth]; exact T.act _ _

theorem sq_four (u : Ext f) (hu : u.x = 1) : u^2 ∈ fourth f μ ν := by
  rw [eq_inc f hu,pow_two,inc_inc,inc_fourth]; exact ⟨T.dblμ _,T.dbl _⟩

/-- Ein Element von P₃ außerhalb P₄ erzeugt mit seinem Quadrat und seinen Kommutatoren P₄. -/
theorem fourth_of (S : Subgroup (Ext f)) {l : Ext f} (hl : l ∈ third f μ) (hl' : l ∉ fourth f μ ν)
    (h2 : l^2 ∈ S) (hb : ∀ g : Ext f, ⁅g,l⁆ ∈ S) : fourth f μ ν ≤ S := by
  rintro u ⟨h1,h3,h4⟩
  rw [eq_inc f h1]
  have hν : ν l.a ≠ 0 := fun h => hl' ⟨hl.1,hl.2,h⟩
  rcases T.gen l.a hl.2 hν u.a h3 h4 with h | h | ⟨x,h⟩
  · rw [h]; exact one_mem S
  · rw [h,← inc_inc,← eq_inc f hl.1,← pow_two]; exact h2
  · have := hb (sec f x)
    rw [eq_inc f hl.1,inc_br] at this
    rw [h]; exact this

end

/-- Daten des Quotienten: P₂(Q) = ⟨c⟩ von der Ordnung zwei, P₃(Q) = 1, P₁(Q) = ⟨us⟩, Q = ⟨xs⟩. -/
structure Base (Q : Type) [Group Q] (c : Q) (us xs : Set Q) : Prop where
  top : Subgroup.closure xs = ⊤
  one : series Q 1 = Subgroup.closure us
  two : ∀ x, x ∈ series Q 2 ↔ x = 1 ∨ x = c
  ne : c ≠ 1
  sq : c * c = 1
  three : series Q 3 = ⊥

variable {c : Q} {us xs : Set Q}

theorem Base.central (B : Base Q c us xs) (x : Q) : x * c = c * x := by
  have h := br_mem (i := 2) ((B.two c).mpr (.inr rfl)) x
  rw [B.three,Subgroup.mem_bot,commutatorElement_eq_one_iff_mul_comm] at h
  exact h.symm

/-- Normalteiler B_v = P₃ ∪ (c-Nebenklasse mit μ = v). -/
def wall (T : Tri φ μ ν) (B : Base Q c us xs) (f : cocycles φ) (hc : μ (f.val c c) = 0) (v : ZMod 2) : Subgroup (Ext f) where
  carrier := {u | (u.x = 1 ∧ μ u.a = 0) ∨ (u.x = c ∧ μ u.a = v)}
  one_mem' := .inl ⟨rfl,map_zero _⟩
  mul_mem' := by
    have hμ (x : Q) (a : A) : μ (φ x a) = μ a := by have := (T.act x a).1; rwa [map_sub,sub_eq_zero] at this
    have h2 : ∀ v : ZMod 2, v + v = 0 := by decide
    rintro ⟨a,x⟩ ⟨b,y⟩ h1 h2'
    change (x*y = 1 ∧ μ (a + φ x b + f.val x y) = 0) ∨ (x*y = c ∧ μ (a + φ x b + f.val x y) = v)
    rw [map_add,map_add,hμ]
    rcases h1 with ⟨h1,h3⟩ | ⟨h1,h3⟩ <;> rcases h2' with ⟨h4,h5⟩ | ⟨h4,h5⟩ <;> dsimp only at h1 h3 h4 h5 <;> subst h1 <;> subst h4 <;> rw [h3,h5]
    · left; rw [f.2.1,map_zero]; simp
    · right; rw [f.2.1,map_zero]; simp
    · right; rw [f.2.2.1,map_zero]; simp
    · left; rw [hc,B.sq,h2]; simp
  inv_mem' := by
    have hμ (x : Q) (a : A) : μ (φ x a) = μ a := by have := (T.act x a).1; rwa [map_sub,sub_eq_zero] at this
    have hi : c⁻¹ = c := inv_eq_of_mul_eq_one_left B.sq
    have hs : ∀ v : ZMod 2, -v = v := by decide
    rintro ⟨a,x⟩ h1
    change (x⁻¹ = 1 ∧ μ (-(φ x⁻¹ a) - f.val x⁻¹ x) = 0) ∨ (x⁻¹ = c ∧ μ (-(φ x⁻¹ a) - f.val x⁻¹ x) = v)
    rw [map_sub,map_neg,hμ]
    rcases h1 with ⟨h1,h3⟩ | ⟨h1,h3⟩ <;> dsimp only at h1 h3 <;> subst h1 <;> rw [h3]
    · left; rw [inv_one,f.2.1,map_zero]; simp
    · right; rw [hi,hc,hs]; simp

/-! ### Ruhige Elemente modulo eines Normalteilers -/

def rest {Γ : Type} [Group Γ] (N : Subgroup Γ) [N.Normal] : Subgroup Γ := calm.comap (QuotientGroup.mk' N)

theorem mem_rest {Γ : Type} [Group Γ] (N : Subgroup Γ) [N.Normal] (u : Γ) : u ∈ rest N ↔ u^2 ∈ N ∧ ∀ g : Γ, ⁅g,u⁆ ∈ N := by
  have one (x : Γ) : QuotientGroup.mk' N x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff x
  change (_ ∈ Subgroup.center _ ∧ _) ↔ _
  rw [← map_pow,one,and_comm,Subgroup.mem_center_iff]
  refine and_congr_right fun _ => ⟨fun h g => ?_,fun h g => ?_⟩
  · rw [← one,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]; exact h _
  · obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N g
    have := h g
    rwa [← one,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at this

theorem series_rest {Γ : Type} [Group Γ] (N : Subgroup Γ) [N.Normal] (i : ℕ) : series Γ (i+1) ≤ N ↔ series Γ i ≤ rest N := by
  rw [← series_quotient_eq_bot_iff,series_succ_eq_bot_iff,← series_map (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective _)]
  constructor
  · rintro ⟨h1,h2⟩ u hu; exact ⟨h2 ⟨u,hu,rfl⟩,h1 _ ⟨u,hu,rfl⟩⟩
  · intro h
    refine ⟨?_,?_⟩
    · rintro _ ⟨u,hu,rfl⟩; exact (h hu).2
    · rintro _ ⟨u,hu,rfl⟩; exact (h hu).1

theorem of_div {Γ : Type} [Group Γ] {S : Subgroup Γ} {u w : Γ} (h : u*w⁻¹ ∈ S) (hw : w ∈ S) : u ∈ S := by
  have := S.mul_mem h hw; rwa [inv_mul_cancel_right] at this

section

variable (T : Tri φ μ ν) (B : Base Q c us xs) (f : cocycles φ)

theorem mem_ker' {u : Ext f} : u ∈ (proj f).ker ↔ u.x = 1 := Iff.rfl

include T in
theorem ker_rest (N : Subgroup (Ext f)) [N.Normal] (hN : fourth f μ ν ≤ N) : (proj f).ker ≤ rest N := fun u hu =>
  (mem_rest N u).mpr ⟨hN (sq_four T f u hu),fun g => hN (br_four T f g u hu)⟩

theorem third_rest : fourth f μ ν ≤ third f μ := fun _ h => ⟨h.1,h.2.1⟩

theorem div_ker {u w : Ext f} (h : u.x = w.x) : u*w⁻¹ ∈ (proj f).ker := by
  change u.x * w.x⁻¹ = 1; rw [h,mul_inv_cancel]

include T B in
theorem gen_rest (N : Subgroup (Ext f)) [N.Normal] (hN : fourth f μ ν ≤ N) (u : Ext f) :
    u ∈ rest N ↔ u^2 ∈ N ∧ ∀ x ∈ xs, ⁅sec f x,u⁆ ∈ N := by
  rw [mem_rest]
  refine and_congr_right fun _ => ⟨fun h x _ => h _,fun h => ?_⟩
  let π := QuotientGroup.mk' N
  have one (x : Ext f) : π x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff x
  let C : Subgroup (Ext f) := (Subgroup.centralizer {π u}).comap π
  have hC (g : Ext f) : g ∈ C ↔ ⁅g,u⁆ ∈ N := by
    change π g ∈ Subgroup.centralizer {π u} ↔ _
    rw [← one,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,Subgroup.mem_centralizer_singleton_iff]
    exact eq_comm.trans (by exact Iff.rfl) |>.trans eq_comm
  have hk : (proj f).ker ≤ C := fun k hk => (hC k).mpr (by
    have := hN (br_four T f u k hk)
    rw [← commutatorElement_inv]; exact N.inv_mem this)
  have key : ∀ q ∈ Subgroup.closure xs, sec f q ∈ C := by
    intro q hq
    refine Subgroup.closure_induction (p := fun q _ => sec f q ∈ C) (fun x hx => (hC _).mpr (h x hx)) ?_ ?_ ?_ hq
    · exact C.one_mem
    · intro a b _ _ ha hb
      exact of_div (hk (div_ker f (w := sec f a * sec f b) rfl)) (C.mul_mem ha hb)
    · intro a _ ha
      exact of_div (hk (div_ker f (w := (sec f a)⁻¹) rfl)) (C.inv_mem ha)
  intro g
  exact (hC g).mp (of_div (hk (div_ker f (w := sec f g.x) rfl)) (key _ (by rw [B.top]; exact Subgroup.mem_top _)))

/-- Zulässigkeit in Werten. -/
theorem adm_iff :
    Adm f μ ν ↔ ∃ h1 : μ (f.val c c) = 0, (∀ x ∈ xs, ⁅sec f x,sec f c⁆ ∈ third f μ) ∧
      (ν (f.val c c) ≠ 0 ∨ ∃ x ∈ xs, ⁅sec f x,sec f c⁆ ∉ fourth f μ ν) ∧
      ∀ v, ¬ ∀ u ∈ us, (sec f u)^2 ∈ wall T B f h1 v ∧ ∀ x ∈ xs, ⁅sec f x,sec f u⁆ ∈ wall T B f h1 v := by
  have n3 := third_normal T f
  have n4 := fourth_normal T f
  have h43 : fourth f μ ν ≤ third f μ := third_rest f
  have csq : (sec f c)^2 = incHom f (.ofAdd (f.val c c)) := by
    rw [pow_two,Ext.sec_mul,B.sq]; exact mul_one _
  have over (i : ℕ) (q : Q) (hq : q ∈ series Q i) : ∃ p ∈ series (Ext f) i, p.x = q := by
    rw [← series_map (proj f) (proj_onto f)] at hq; exact hq
  have down (i : ℕ) {p : Ext f} (hp : p ∈ series (Ext f) i) : p.x ∈ series Q i := by
    rw [← series_map (proj f) (proj_onto f)]; exact ⟨p,hp,rfl⟩
  have third_mem (x : Ext f) (hx : x ∈ third f μ) (v) (h1) : x ∈ wall T B f h1 v := .inl hx
  -- c-Element
  have c3 : (∃ h1 : μ (f.val c c) = 0, ∀ x ∈ xs, ⁅sec f x,sec f c⁆ ∈ third f μ) ↔ sec f c ∈ rest (third f μ) := by
    rw [gen_rest T B f _ h43,csq,inc_third]; exact ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,b⟩⟩
  have c4 (h1 : μ (f.val c c) = 0) : (ν (f.val c c) ≠ 0 ∨ ∃ x ∈ xs, ⁅sec f x,sec f c⁆ ∉ fourth f μ ν) ↔ sec f c ∉ rest (fourth f μ ν) := by
    rw [gen_rest T B f _ le_rfl,csq,inc_fourth]
    constructor
    · rintro (h | ⟨x,hx,h⟩) ⟨k1,k2⟩
      · exact h k1.2
      · exact h (k2 x hx)
    · intro h
      by_contra hn
      push Not at hn
      exact h ⟨⟨h1,hn.1⟩,hn.2⟩
  have two_rest (N : Subgroup (Ext f)) [N.Normal] (hN : fourth f μ ν ≤ N) (hc : sec f c ∈ rest N) : series (Ext f) 2 ≤ rest N := by
    intro p hp
    rcases (B.two _).mp (down 2 hp) with h | h
    · exact ker_rest T f N hN h
    · exact of_div (ker_rest T f N hN (div_ker f (w := sec f c) h)) hc
  have walls (h1 : μ (f.val c c) = 0) (hc : sec f c ∈ rest (third f μ)) (v : ZMod 2) : (∀ u ∈ us, (sec f u)^2 ∈ wall T B f h1 v ∧
      ∀ x ∈ xs, ⁅sec f x,sec f u⁆ ∈ wall T B f h1 v) ↔ series (Ext f) 2 ≤ wall T B f h1 v := by
    have h3 : third f μ ≤ wall T B f h1 v := fun x hx => third_mem x hx v h1
    have nw : (wall T B f h1 v).Normal := ⟨by
      intro u hu g
      have : ⁅g,u⁆ ∈ third f μ := by
        have : u ∈ rest (third f μ) := by
          rcases hu with hu | hu
          · exact ker_rest T f _ h43 hu.1
          · exact of_div (ker_rest T f _ h43 (div_ker f (w := sec f c) hu.1)) hc
        exact ((mem_rest _ _).mp this).2 g
      have e : g*u*g⁻¹ = ⁅g,u⁆*u := by rw [commutatorElement_def]; group
      rw [e]; exact mul_mem (h3 this) hu⟩
    have h4 := h43.trans h3
    rw [series_rest]
    constructor
    · intro h p hp
      have hq := down 1 hp
      rw [B.one] at hq
      have key : ∀ q ∈ Subgroup.closure us, sec f q ∈ rest (wall T B f h1 v) := by
        intro q hq
        refine Subgroup.closure_induction (p := fun q _ => sec f q ∈ rest (wall T B f h1 v))
          (fun u hu => (gen_rest T B f _ h4 _).mpr (h u hu)) (one_mem _) ?_ ?_ hq
        · intro a b _ _ ha hb
          exact of_div (ker_rest T f _ h4 (div_ker f (w := sec f a * sec f b) rfl)) (mul_mem ha hb)
        · intro a _ ha
          exact of_div (ker_rest T f _ h4 (div_ker f (w := (sec f a)⁻¹) rfl)) (inv_mem ha)
      exact of_div (ker_rest T f _ h4 (div_ker f (w := sec f p.x) rfl)) (key _ hq)
    · intro h u hu
      obtain ⟨p,hp,hx⟩ := over 1 u (by rw [B.one]; exact Subgroup.subset_closure hu)
      exact (gen_rest T B f _ h4 _).mp (of_div (ker_rest T f _ h4 (div_ker f (w := p) hx.symm)) (h hp))
  obtain ⟨m0,hm0,hmx⟩ := over 2 c ((B.two c).mpr (.inr rfl))
  constructor
  · intro H
    have hc2 : sec f c ∈ series (Ext f) 2 := of_div (H.two (div_ker f (w := m0) hmx.symm)) hm0
    have hr3 := (series_rest (third f μ) 2).mp H.three.le hc2
    obtain ⟨h1,h2⟩ := c3.mpr hr3
    refine ⟨h1,h2,(c4 h1).mpr fun h => ?_,fun v h => ?_⟩
    · have := (series_rest (fourth f μ ν) 2).mpr (two_rest _ le_rfl h)
      rw [H.three] at this
      obtain ⟨a,ha,ha'⟩ := T.inner
      exact ha' ((inc_fourth f μ ν a).mp (this ((inc_third f μ a).mpr ha))).2
    · obtain ⟨a,ha⟩ := T.outer
      rcases (walls h1 hr3 v).mp h (H.two (show incHom f (.ofAdd a) ∈ (proj f).ker from rfl)) with h | h
      · exact ha h.2
      · exact B.ne h.1.symm
  · rintro ⟨h1,h2,h3,h4⟩
    have hr3 := c3.mp ⟨h1,h2⟩
    have hr4 := (c4 h1).mp h3
    have le3 : series (Ext f) 3 ≤ third f μ := (series_rest _ 2).mpr (two_rest _ h43 hr3)
    have le4 : series (Ext f) 4 ≤ fourth f μ ν := (series_rest _ 3).mpr fun u hu => ker_rest T f _ le_rfl (le3 hu).1
    -- Element von P₃ außerhalb P₄
    obtain ⟨l,hl,hl'⟩ : ∃ l ∈ series (Ext f) 3, l ∉ fourth f μ ν := by
      by_contra hn
      push Not at hn
      have := (series_rest (fourth f μ ν) 2).mp hn hm0
      exact hr4 (of_div (ker_rest T f _ le_rfl (div_ker f (w := m0) hmx.symm)) this)
    have ge4 : fourth f μ ν ≤ series (Ext f) 4 := by
      refine fourth_of T f _ (le3 hl) hl' (sq_mem hl) fun g => ?_
      rw [← commutatorElement_inv]; exact inv_mem (br_mem hl g)
    have e4 := le_antisymm le4 ge4
    have ge3 : third f μ ≤ series (Ext f) 3 := by
      intro u hu
      by_cases h : u ∈ fourth f μ ν
      · exact series_antitone (by decide : 3 ≤ 4) (ge4 h)
      · refine of_div (series_antitone (by decide : 3 ≤ 4) (ge4 ?_)) hl
        have hl3 := le3 hl
        have k1 : ν u.a = 1 := zcase _ fun h' => h ⟨hu.1,hu.2,h'⟩
        have k2 : ν l.a = 1 := zcase _ fun h' => hl' ⟨hl3.1,hl3.2,h'⟩
        rw [eq_inc f hu.1,eq_inc f hl3.1,← map_inv,← map_mul]
        change incHom f (.ofAdd (u.a + -l.a)) ∈ _
        rw [inc_fourth,map_add,map_add,map_neg,map_neg,hu.2,hl3.2,k1,k2]; decide
    refine ⟨?_,le_antisymm le3 ge3,e4⟩
    -- Element von P₂ in A außerhalb P₃
    obtain ⟨p,hp,hp'⟩ := not_le_iff_exists_mem_notMem.mp fun h => h4 (μ m0.a) ((walls h1 hr3 _).mpr h)
    have hmw : m0 ∈ wall T B f h1 (μ m0.a) := .inr ⟨hmx,rfl⟩
    obtain ⟨b,hb,hbx,hbμ⟩ : ∃ b ∈ series (Ext f) 2, b.x = 1 ∧ μ b.a ≠ 0 := by
      rcases (B.two _).mp (down 2 hp) with h | h
      · exact ⟨p,hp,h,fun h' => hp' (.inl ⟨h,h'⟩)⟩
      · have hx : (p*m0⁻¹).x = 1 := div_ker f (h.trans hmx.symm)
        exact ⟨p*m0⁻¹,mul_mem hp (inv_mem hm0),hx,fun h' => hp' (of_div (.inl ⟨hx,h'⟩) hmw)⟩
    intro u hu
    have hu : u.x = 1 := hu
    have s32 : series (Ext f) 3 ≤ series (Ext f) 2 := series_antitone (by decide)
    by_cases h : μ u.a = 0
    · exact s32 (ge3 ⟨hu,h⟩)
    · refine of_div (s32 (ge3 ?_)) hb
      rw [eq_inc f hu,eq_inc f hbx,← map_inv,← map_mul]
      change incHom f (.ofAdd (u.a + -b.a)) ∈ _
      rw [inc_third,map_add,map_neg,zcase _ h,zcase _ hbμ]; decide

/-- Zulässige Erweiterungen haben N₀ als Radikal, also ist der Kern charakteristisch. -/
theorem Adm.radical_eq (B : Base Q c us xs) {f : cocycles φ} (H : Adm f μ ν) (T : Tri φ μ ν) (h5 : Five (Ext f)) :
    radical h5 = (proj f).ker := by
  have n4 := fourth_normal T f
  ext u
  rw [mem_radical]
  constructor
  · rintro ⟨h1,h2,h3⟩
    have hx : u.x ∈ series Q 2 := by rw [← series_map (proj f) (proj_onto f)]; exact ⟨u,h1,rfl⟩
    refine ((B.two _).mp hx).resolve_right fun hx => ?_
    rw [H.four] at h2 h3
    have hu : u ∈ rest (fourth f μ ν) := (mem_rest _ _).mpr ⟨h2,fun g => by
      rw [← commutatorElement_inv]; exact inv_mem (h3 g)⟩
    have : series (Ext f) 2 ≤ rest (fourth f μ ν) := by
      intro p hp
      have hpx : p.x ∈ series Q 2 := by rw [← series_map (proj f) (proj_onto f)]; exact ⟨p,hp,rfl⟩
      rcases (B.two _).mp hpx with h | h
      · exact ker_rest T f _ le_rfl h
      · exact of_div (ker_rest T f _ le_rfl (div_ker f (w := u) (h.trans hx.symm))) hu
    have := (series_rest (fourth f μ ν) 2).mpr this
    rw [H.three] at this
    obtain ⟨a,ha,ha'⟩ := T.inner
    exact ha' ((inc_fourth f μ ν a).mp (this ((inc_third f μ a).mpr ha))).2
  · intro hu
    rw [H.four]
    exact ⟨H.two hu,sq_four T f u hu,fun g => by
      rw [← commutatorElement_inv]; exact inv_mem (br_four T f g u hu)⟩

theorem Adm.five {f : cocycles φ} (H : Adm f μ ν) (T : Tri φ μ ν) : Five (Ext f) := ⟨by
  have n4 := fourth_normal T f
  refine (series_succ_eq_bot_iff 4).mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
  · rw [H.four] at hx
    rw [eq_inc f hx.1,pow_two,inc_inc,(T.fix _ hx.2.1 hx.2.2).1]; rfl
  · rw [H.four] at hx
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    rw [← commutatorElement_eq_one_iff_mul_comm,eq_inc f hx.1,inc_br,(T.fix _ hx.2.1 hx.2.2).2,sub_self]; rfl⟩

/-- Zulässige Erweiterungen sind gut im Sinn von `types_eq_orbits`. -/
theorem Adm.good (B : Base Q c us xs) {f : cocycles φ} (H : Adm f μ ν) (T : Tri φ μ ν) : Good f :=
  ⟨H.five T,H.radical_eq B T _⟩

end

end Gruppen2048.Fifth
