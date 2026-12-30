module
public import Gruppen2048.ShortNextRankTwo

/-! Volle dritte Schicht aus zwei unabhängigen Marken.
Die letzte zentrale Gerade entsteht durch Quadrate oder durch Kommutatoren. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextRank
open Ext LastPair ThirdSingle Chain
open scoped commutatorElement

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {A Q : Type} [AddCommGroup A] [Group Q] {φ : Q →* AddAut A}
variable {xs cs : List Q} {μ ν : A →+ ZMod 2}

theorem cover (B : Base xs cs) (T : Flags φ μ ν) (f : cocycles φ)
    (h : Independent f xs cs μ ν) (z : A) :
    ∃ a : A, incHom f (.ofAdd a) ∈ series (Ext f) 3 ∧ μ a = μ z ∧ ν a = ν z := by
  let M : AddSubgroup A := {
    carrier := {a | incHom f (.ofAdd a) ∈ series (Ext f) 3}
    zero_mem' := (one_mem (series (Ext f) 3) : (1 : Ext f) ∈ _)
    add_mem' := fun {a b} ha hb => by
      have := (series (Ext f) 3).mul_mem ha hb
      rwa [← map_mul] at this
    neg_mem' := fun {a} ha => by
      have := (series (Ext f) 3).inv_mem ha
      rwa [← map_inv] at this }
  have hit (χ : A →+ ZMod 2) (hs : ¬series (Ext f) 3 ≤ third f χ) :
      ∃ a ∈ M, χ a ≠ 0 := by
    obtain ⟨u,hu,hn⟩ := not_le_iff_exists_mem_notMem.mp hs
    have hu1 : u.x = 1 := to_ker B f hu
    refine ⟨u.a,?_,fun he => hn ⟨hu1,he⟩⟩
    change incHom f (.ofAdd u.a) ∈ series (Ext f) 3
    rwa [← eq_inc f hu1]
  obtain ⟨a,ma,ha⟩ := hit μ (mt (mark_zero B T.first f).mpr h.1)
  obtain ⟨b,mb,hb⟩ : ∃ b ∈ M, if ν a = 0 then ν b ≠ 0 else μ b ≠ ν b := by
    by_cases hv : ν a = 0
    · simp only [hv, ↓reduceIte]
      exact hit ν (mt (mark_zero B T.second f).mpr h.2.1)
    · obtain ⟨b,mb,hb⟩ := hit (μ-ν) (mt (mark_eq B T.first T.second f).mpr h.2.2)
      refine ⟨b,mb,?_⟩
      simpa only [hv, ↓reduceIte, AddMonoidHom.sub_apply, ne_eq, sub_eq_zero] using hb
  have two : ∀ a b c d : ZMod 2, a ≠ 0 → (if b = 0 then d ≠ 0 else c ≠ d) →
      ∀ x y : ZMod 2, ∃ i j : Fin 2, i.val • a + j.val • c = x ∧ i.val • b + j.val • d = y := by
    decide +kernel
  obtain ⟨i,j,h1,h2⟩ := two (μ a) (ν a) (μ b) (ν b) ha hb (μ z) (ν z)
  have mem : i.val • a + j.val • b ∈ M := add_mem (nsmul_mem ma _) (nsmul_mem mb _)
  refine ⟨_,mem,?_,?_⟩
  · rwa [map_add,map_nsmul,map_nsmul]
  · rwa [map_add,map_nsmul,map_nsmul]

theorem bottom (B : Base xs cs) (T : Flags φ μ ν) (f : cocycles φ)
    (h : Independent f xs cs μ ν) : fourth f μ ν ≤ series (Ext f) 4 := by
  rintro u ⟨hu,hμ,hν⟩
  rw [eq_inc f hu]
  have lift (b : A) : ∃ a : A, incHom f (.ofAdd a) ∈ series (Ext f) 3 ∧
      (b-a)+(b-a) = 0 ∧ ∀ x, φ x (b-a) = b-a := by
    obtain ⟨a,ha,hm,hn⟩ := cover B T f h b
    exact ⟨a,ha,T.fix _ (by rw [map_sub,hm,sub_self]) (by rw [map_sub,hn,sub_self])⟩
  rcases T.gen _ hμ hν with ⟨b,hb⟩ | ⟨x,b,hb⟩
  · obtain ⟨a,ha,hz,_⟩ := lift b
    have he : b+b = a+a := sub_eq_zero.mp (by convert hz using 1; abel)
    rw [hb,he,← inc_inc,← pow_two]
    exact sq_mem ha
  · obtain ⟨a,ha,_,hz⟩ := lift b
    have he : φ x b - b = φ x a - a := by
      have hx := hz x
      rw [map_sub] at hx
      calc
        φ x b - b = (φ x b - φ x a) + (φ x a - b) := by abel
        _ = φ x a - a := by rw [hx]; abel
    rw [hb,he]
    have hm := br_mem ha (sec f x)
    rw [← commutatorElement_inv] at hm
    have hm' := inv_mem hm
    rw [inv_inv,inc_br] at hm'
    exact hm'

theorem exact_iff (B : Base xs cs) (T : Flags φ μ ν) (f : cocycles φ) :
    series (Ext f) 3 = (proj f).ker ↔ Independent f xs cs μ ν := by
  refine ⟨required B T f,fun h => le_antisymm (to_ker B f) ?_⟩
  intro u hu
  obtain ⟨a,ha,hm,hn⟩ := cover B T f h u.a
  apply of_div _ ha
  have sub : series (Ext f) 4 ≤ series (Ext f) 3 := series_antitone (by decide +kernel)
  apply sub
  apply bottom B T f h
  rw [eq_inc f (show u.x = 1 from hu),← map_inv,← map_mul]
  change incHom f (.ofAdd (u.a + -a)) ∈ _
  rw [inc_fourth,map_add,map_add,map_neg,map_neg,hm,hn]
  exact ⟨add_neg_cancel _,add_neg_cancel _⟩

theorem layers (B : Base xs cs) (T : Flags φ μ ν) (f : cocycles φ)
    (h : Independent f xs cs μ ν) :
    series (Ext f) 3 = (proj f).ker ∧ series (Ext f) 4 = fourth f μ ν ∧ Five (Ext f) := by
  have e3 := (exact_iff B T f).mpr h
  have hn : (fourth f μ ν).Normal := ⟨by
    rintro u ⟨h1,h2,h3⟩ g
    rw [eq_inc f h1,inc_conj,(T.fix _ h2 h3).2,inc_fourth]
    exact ⟨h2,h3⟩⟩
  have e4 : series (Ext f) 4 = fourth f μ ν := by
    refine le_antisymm ((series_rest _ 3).mpr ?_) (bottom B T f h)
    rw [e3]
    intro u hu
    rw [eq_inc f (show u.x = 1 from hu),mem_rest,pow_two,inc_inc,inc_fourth]
    have dbl (χ : A →+ ZMod 2) (a : A) : χ (a+a) = 0 := by
      rw [map_add]; generalize χ a = y; revert y; decide +kernel
    refine ⟨⟨dbl _ _,dbl _ _⟩,fun g => ?_⟩
    rw [inc_br,inc_fourth,map_sub,map_sub,T.first _ _,T.second _ _,sub_self,sub_self]
    exact ⟨rfl,rfl⟩
  refine ⟨e3,e4,⟨(series_succ_eq_bot_iff 4).mpr ⟨fun x hx => ?_,fun x hx => ?_⟩⟩⟩
  · rw [e4] at hx
    rw [eq_inc f hx.1,pow_two,inc_inc,(T.fix _ hx.2.1 hx.2.2).1]; rfl
  · rw [e4] at hx
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    rw [← commutatorElement_eq_one_iff_mul_comm,eq_inc f hx.1,inc_br,(T.fix _ hx.2.1 hx.2.2).2,sub_self]; rfl

#print axioms exact_iff
#print axioms layers
end Gruppen2048.Fifth.ShortNextRank
