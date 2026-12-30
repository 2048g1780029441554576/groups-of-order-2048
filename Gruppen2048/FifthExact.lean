module

public import Gruppen2048.FifthLayer
public import Gruppen2048.FifthPairs

/-! Zulässigkeit: der Kern K ist genau das dritte Reihenglied der Erweiterung, wenn auf den Werten der
Quadrate und Kommutatoren der zweiten Schicht keines der drei Funktionale K → ℤ/2 verschwindet. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

open PC Ext Descent
open scoped commutatorElement

/-- Die drei nichttrivialen Funktionale. -/
def low : ZMod 4 →+ ZMod 2 where
  toFun x := if x = 0 ∨ x = 2 then 0 else 1
  map_zero' := by decide
  map_add' := by decide
def fun3 : Fin 3 → (K →+ ZMod 2)
  | 0 => low.comp (AddMonoidHom.fst _ _)
  | 1 => AddMonoidHom.snd _ _
  | 2 => low.comp (AddMonoidHom.fst _ _) + AddMonoidHom.snd _ _

theorem fun3_act (l : Fin 3) (g : Bool × Bool) (a : K) : fun3 l (actA g a) = fun3 l a := by
  revert l g a; decide

/-- Eine Untergruppe von K, auf der kein Funktional verschwindet, ist ganz K. -/
theorem full_of_fun3 (M : AddSubgroup K) (h : ∀ l, ∃ a ∈ M, fun3 l a ≠ 0) : M = ⊤ := by
  obtain ⟨a,ha,ha'⟩ := h 0
  obtain ⟨b,hb,hb'⟩ := h 1
  obtain ⟨c,hc,hc'⟩ := h 2
  have key : ∀ a b : K, fun3 0 a ≠ 0 → (if a.2 = 0 then fun3 1 b ≠ 0 else fun3 2 b ≠ 0) →
      ∀ x : K, ∃ i j : Fin 4, i.val • a + j.val • b = x := by decide +kernel
  refine (AddSubgroup.eq_top_iff' M).mpr fun x => ?_
  by_cases h0 : a.2 = 0
  · obtain ⟨i,j,rfl⟩ := key a b ha' (by rw [if_pos h0]; exact hb') x
    exact add_mem (nsmul_mem ha _) (nsmul_mem hb _)
  · obtain ⟨i,j,rfl⟩ := key a c ha' (by rw [if_neg h0]; exact hc') x
    exact add_mem (nsmul_mem ha _) (nsmul_mem hc _)

variable {Q : Type} [Group Q] {φ : Q →* AddAut K}

/-- Der Kern ist das dritte Reihenglied. -/
def Exact (f : cocycles φ) : Prop := series (Ext f) 3 = (proj f).ker

theorem proj_surj (f : cocycles φ) : Function.Surjective (proj f) := fun x => ⟨sec f x,rfl⟩

/-- Kern von λ im Kern K. -/
def sheet (hφ : Switched φ) (f : cocycles φ) (l : Fin 3) : Subgroup (Ext f) where
  carrier := {u | u.x = 1 ∧ fun3 l u.a = 0}
  one_mem' := ⟨rfl,map_zero _⟩
  mul_mem' := by
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨h1,h2⟩ ⟨h3,h4⟩
    dsimp only at h1 h3; subst h1; subst h3
    refine ⟨one_mul _,?_⟩
    change fun3 l (a + φ 1 b + f.val 1 1) = 0
    rw [f.2.1,add_zero,map_one,map_add]
    change _ + fun3 l b = 0
    rw [h2,h4,add_zero]
  inv_mem' := by
    rintro ⟨a,x⟩ ⟨h1,h2⟩
    dsimp only at h1; subst h1
    refine ⟨inv_one,?_⟩
    change fun3 l (-(φ (1:Q)⁻¹ a) - f.val (1:Q)⁻¹ 1) = 0
    rw [inv_one,f.2.1,sub_zero,map_one,map_neg]
    change -fun3 l a = 0
    rw [h2,neg_zero]

theorem inc_mem_sheet (hφ : Switched φ) (f : cocycles φ) (l : Fin 3) (a : K) :
    incHom f (.ofAdd a) ∈ sheet hφ f l ↔ fun3 l a = 0 := ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

theorem conj_inc (f : cocycles φ) (g : Ext f) (a : K) :
    g * incHom f (.ofAdd a) * g⁻¹ = incHom f (.ofAdd (φ g.x a)) := by
  rw [mul_inv_eq_iff_eq_mul]; exact Fifth.sec_inc f g.a g.x a

theorem ker_inc (f : cocycles φ) {u : Ext f} (h : u.x = 1) : u = incHom f (.ofAdd u.a) := Ext.ext rfl h

instance (hφ : Switched φ) (f : cocycles φ) (l : Fin 3) : (sheet hφ f l).Normal where
  conj_mem := by
    intro u hu g
    rw [ker_inc f hu.1,conj_inc,inc_mem_sheet]
    obtain ⟨s,hs⟩ := hφ g.x
    rw [hs,fun3_act]; exact hu.2

/-- Elemente, die im Quotienten zentral und von der Ordnung höchstens zwei sind. -/
def calm {Γ : Type} [Group Γ] : Subgroup Γ where
  carrier := {g | g ∈ Subgroup.center Γ ∧ g^2 = 1}
  one_mem' := ⟨one_mem _,one_pow 2⟩
  mul_mem' := by
    rintro a b ⟨h1,h2⟩ ⟨h3,h4⟩
    refine ⟨mul_mem h1 h3,?_⟩
    have : Commute a b := (Subgroup.mem_center_iff.mp h3 a)
    rw [this.mul_pow,h2,h4,one_mul]
  inv_mem' := by
    rintro a ⟨h1,h2⟩
    exact ⟨inv_mem h1,by rw [inv_pow,h2,inv_one]⟩

/-- Kriterium. y sind Hebungen der Erzeuger, ts und tc die Werte der Quadrate und Kommutatoren. -/
theorem exact_iff (hφ : Switched φ) (f : cocycles φ) (xs : List Q) (hx : ∀ x : Q, ∃ n, PC.word xs n = x)
    (cs : List Q) (h2 : series Q 2 = Subgroup.closure {c | c ∈ cs}) (h3 : series Q 3 = ⊥) (ts : Q → K) (tc : Q → Q → K)
    (hs : ∀ c ∈ cs, sec f c * sec f c = incHom f (.ofAdd (ts c)))
    (hc : ∀ c ∈ cs, ∀ x ∈ xs, sec f x * sec f c = incHom f (.ofAdd (tc c x)) * (sec f c * sec f x)) :
    Exact f ↔ ∀ l, ∃ c ∈ cs, fun3 l (ts c) ≠ 0 ∨ ∃ x ∈ xs, fun3 l (tc c x) ≠ 0 := by
  have hle : series (Ext f) 3 ≤ (proj f).ker := by
    rw [← Subgroup.map_eq_bot_iff,series_map _ (proj_surj f),h3]
  -- Vergleich mit den drei Blättern
  have step1 : Exact f ↔ ∀ l, ¬ series (Ext f) 3 ≤ sheet hφ f l := by
    constructor
    · intro h l hn
      rw [h] at hn
      have : ∀ l, ∃ a, fun3 l a ≠ 0 := by decide
      obtain ⟨a,ha⟩ := this l
      exact ha ((inc_mem_sheet hφ f l a).mp (hn (show (proj f) (incHom f (.ofAdd a)) = 1 from rfl)))
    · intro h
      refine le_antisymm hle fun u hu => ?_
      let M : AddSubgroup K := {
        carrier := {a | incHom f (.ofAdd a) ∈ series (Ext f) 3}
        zero_mem' := (one_mem (series (Ext f) 3) : (1 : Ext f) ∈ _)
        add_mem' := fun {a b} ha hb => by
          have := (series (Ext f) 3).mul_mem ha hb
          rwa [← map_mul] at this
        neg_mem' := fun {a} ha => by
          have := (series (Ext f) 3).inv_mem ha
          rwa [← map_inv] at this }
      have hM := full_of_fun3 M fun l => by
        obtain ⟨u,hu,hn⟩ := not_le_iff_exists_mem_notMem.mp (h l)
        have h1 : u.x = 1 := hle hu
        refine ⟨u.a,?_,fun h0 => hn ⟨h1,h0⟩⟩
        have h5 := ker_inc f h1
        change incHom f (.ofAdd u.a) ∈ series (Ext f) 3
        rw [← h5]; exact hu
      have : u.a ∈ M := hM ▸ AddSubgroup.mem_top _
      rw [ker_inc f hu]; exact this
  rw [step1]
  refine forall_congr' fun l => ?_
  rw [← not_iff_not,not_not]
  simp only [not_exists,not_and,not_or,not_not]
  let π := QuotientGroup.mk' (sheet hφ f l)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have one_iff (u : Ext f) : π u = 1 ↔ u ∈ sheet hφ f l := QuotientGroup.eq_one_iff u
  -- der Kern ist im Quotienten ruhig
  have hinc (a : K) : π (incHom f (.ofAdd a)) ∈ calm := by
    constructor
    · refine Subgroup.mem_center_iff.mpr fun g => ?_
      obtain ⟨g,rfl⟩ := hπ g
      rw [← map_mul,← map_mul,← mul_inv_eq_one,← map_inv,← map_mul,one_iff]
      have e : g * incHom f (.ofAdd a) * (incHom f (.ofAdd a) * g)⁻¹ = incHom f (.ofAdd (φ g.x a - a)) := by
        rw [mul_inv_rev,← mul_assoc,conj_inc,← map_inv,← map_mul,sub_eq_add_neg]; rfl
      obtain ⟨s,hs⟩ := hφ g.x
      rw [e,inc_mem_sheet,map_sub,hs,fun3_act,sub_self]
    · rw [← map_pow,one_iff,pow_two,← map_mul]
      change incHom f (.ofAdd (a+a)) ∈ _
      rw [inc_mem_sheet]
      have key : ∀ l a, fun3 l (a+a) = 0 := by decide
      exact key l a
  have hquot : series (Ext f) 3 ≤ sheet hφ f l ↔ series (Ext f) 2 ≤ calm.comap π := by
    rw [← series_quotient_eq_bot_iff,series_succ_eq_bot_iff,← series_map π hπ]
    constructor
    · rintro ⟨h1,h2⟩ u hu
      exact ⟨h2 ⟨u,hu,rfl⟩,h1 _ ⟨u,hu,rfl⟩⟩
    · intro h
      refine ⟨?_,?_⟩
      · rintro _ ⟨u,hu,rfl⟩; exact (h hu).2
      · rintro _ ⟨u,hu,rfl⟩; exact (h hu).1
  have hdec (g h : Ext f) (e : g.x = h.x) : ∃ a, g = incHom f (.ofAdd a) * h := by
    refine ⟨(g*h⁻¹).a,?_⟩
    rw [← ker_inc f (show (g*h⁻¹).x = 1 by change g.x * h.x⁻¹ = 1; rw [e,mul_inv_cancel]),inv_mul_cancel_right]
  have hsheet : series (Ext f) 2 ≤ calm.comap π ↔ ∀ c ∈ cs, π (sec f c) ∈ calm := by
    have hm := series_map (proj f) (proj_surj f) 2
    constructor
    · intro h c hcs
      have : c ∈ series Q 2 := h2 ▸ Subgroup.subset_closure hcs
      rw [← hm] at this
      obtain ⟨u,hu,he⟩ := this
      obtain ⟨a,ha⟩ := hdec (sec f c) u he.symm
      rw [ha,map_mul]; exact mul_mem (hinc a) (h hu)
    · intro h u hu
      have hq : u.x ∈ Subgroup.closure {c | c ∈ cs} := by rw [← h2,← hm]; exact ⟨u,hu,rfl⟩
      have key : ∀ q ∈ Subgroup.closure {c | c ∈ cs}, π (sec f q) ∈ calm := by
        intro q hq
        refine Subgroup.closure_induction (p := fun q _ => π (sec f q) ∈ calm) h ?_ ?_ ?_ hq
        · have : sec f 1 = 1 := rfl
          rw [this,map_one]; exact one_mem _
        · intro q r _ _ hq hr
          obtain ⟨a,ha⟩ := hdec (sec f (q*r)) (sec f q * sec f r) rfl
          rw [ha,map_mul,map_mul]; exact mul_mem (hinc a) (mul_mem hq hr)
        · intro q _ hq
          obtain ⟨a,ha⟩ := hdec (sec f q⁻¹) (sec f q)⁻¹ rfl
          rw [ha,map_mul,map_inv]; exact mul_mem (hinc a) (inv_mem hq)
      obtain ⟨a,ha⟩ := hdec u (sec f u.x) rfl
      change π u ∈ calm
      rw [ha,map_mul]; exact mul_mem (hinc a) (key _ hq)
  rw [hquot,hsheet]
  refine forall₂_congr fun c hcs => ?_
  have hsq : (π (sec f c))^2 = 1 ↔ fun3 l (ts c) = 0 := by
    rw [← map_pow,one_iff,pow_two,hs c hcs,inc_mem_sheet]
  have hcm (x : Q) (hxs : x ∈ xs) : π (sec f x) * π (sec f c) = π (sec f c) * π (sec f x) ↔ fun3 l (tc c x) = 0 := by
    rw [← map_mul,← map_mul,← mul_inv_eq_one,← map_inv,← map_mul,one_iff,hc c hcs x hxs,mul_inv_cancel_right,inc_mem_sheet]
  constructor
  · rintro ⟨h1,h4⟩
    exact ⟨hsq.mp h4,fun x hxs => (hcm x hxs).mp (Subgroup.mem_center_iff.mp h1 _)⟩
  · rintro ⟨h1,h4⟩
    refine ⟨Subgroup.mem_center_iff.mpr fun g => ?_,hsq.mpr h1⟩
    obtain ⟨g,rfl⟩ := hπ g
    let C := Subgroup.centralizer {π (sec f c)}
    have hC (z) : z ∈ C ↔ z * π (sec f c) = π (sec f c) * z := by
      rw [Subgroup.mem_centralizer_singleton_iff]; exact Iff.rfl
    obtain ⟨n,hn⟩ := hx g.x
    have hw : π (PC.word (xs.map (sec f)) n) ∈ C := by
      rw [← PC.word_map]
      refine word_in _ C (fun y hy => ?_) n
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      obtain ⟨x,hxs,rfl⟩ := List.mem_map.mp hz
      exact (hC _).mpr ((hcm x hxs).mpr (h4 x hxs))
    obtain ⟨a,ha⟩ := hdec g (PC.word (xs.map (sec f)) n) (by rw [word_sec_x,hn])
    have ha' : π (incHom f (.ofAdd a)) ∈ C := (hC _).mpr (Subgroup.mem_center_iff.mp (hinc a).1 _).symm
    have := mul_mem ha' hw
    rw [← map_mul,← ha] at this
    exact (hC _).mp this

end Gruppen2048.Fifth
