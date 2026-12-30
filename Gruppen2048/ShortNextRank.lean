module
public import Gruppen2048.FifthAdm
public import Gruppen2048.FifthLinear
public import Gruppen2048.ShortNextBlockScan

/-! Eine Hauptmarke auf einer Erweiterung mit P₃(Q) = 1.
Die Quadrate und die Kommutatoren von Erzeugern von P₂(Q) reichen
für jede invariante Linearform auf dem Erweiterungskern aus. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextRank
open Ext LastPair ThirdSingle Chain
open scoped commutatorElement

set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
variable {A Q : Type} [AddCommGroup A] [Group Q] {φ : Q →* AddAut A}

structure Base (xs cs : List Q) : Prop where
  top : Subgroup.closure {x | x ∈ xs} = ⊤
  two : series Q 2 = Subgroup.closure {c | c ∈ cs}
  three : series Q 3 = ⊥

def Inv (φ : Q →* AddAut A) (χ : A →+ ZMod 2) : Prop :=
  ∀ x a, χ (φ x a) = χ a

variable {xs cs : List Q} {χ : A →+ ZMod 2}

def samples (f : cocycles φ) (xs cs : List Q) : List (Ext f) :=
  cs.flatMap fun c => (sec f c)^2 :: xs.map fun x => ⁅sec f x,sec f c⁆


theorem to_ker (B : Base xs cs) (f : cocycles φ) :
    series (Ext f) 3 ≤ (proj f).ker := by
  rw [← Subgroup.map_eq_bot_iff,series_map _ (proj_onto f),B.three]

theorem normal (I : Inv φ χ) (f : cocycles φ) : (third f χ).Normal := ⟨by
  intro u hu g
  rw [eq_inc f hu.1,inc_conj,inc_third,I]
  exact hu.2⟩

theorem quiet (I : Inv φ χ) (f : cocycles φ) (N : Subgroup (Ext f)) [N.Normal]
    (hN : third f χ ≤ N) : (proj f).ker ≤ rest N := by
  intro u hu
  rw [eq_inc f (show u.x = 1 from hu),mem_rest,pow_two,inc_inc]
  refine ⟨hN ((inc_third _ _ _).mpr ?_), fun g => hN ?_⟩
  · rw [map_add]
    generalize χ u.a = a
    revert a
    decide +kernel
  · rw [inc_br,inc_third,map_sub,I,sub_self]

theorem generators (B : Base xs cs) (f : cocycles φ) (N : Subgroup (Ext f)) [N.Normal]
    (hk : (proj f).ker ≤ rest N) :
    series (Ext f) 3 ≤ N ↔ ∀ u ∈ samples f xs cs, u ∈ N := by
  rw [series_rest N 2]
  have lift : ∀ {H : Subgroup (Ext f)}, (proj f).ker ≤ H →
      ∀ a b : Ext f, a.x = b.x → b ∈ H → a ∈ H :=
    fun {_} h _ _ e hb => of_div (h (div_ker f e)) hb
  have ext (H : Subgroup (Ext f)) (h : (proj f).ker ≤ H)
      (ys : List Q) (t : ∀ x ∈ ys, sec f x ∈ H) (g : Ext f)
      (hg : g.x ∈ Subgroup.closure {x | x ∈ ys}) : g ∈ H := by
    have mem : ∀ q ∈ Subgroup.closure {x | x ∈ ys}, sec f q ∈ H := by
      intro q hq
      refine Subgroup.closure_induction (p := fun q _ => sec f q ∈ H) t ?_ ?_ ?_ hq
      · exact H.one_mem
      · intro a b _ _ ha hb
        exact lift h _ (sec f a * sec f b) rfl (H.mul_mem ha hb)
      · intro a _ ha
        exact lift h _ (sec f a)⁻¹ rfl (H.inv_mem ha)
    exact lift h _ (sec f g.x) rfl (mem _ hg)
  have gen (u : Ext f) (h : ∀ x ∈ xs, ⁅sec f x,u⁆ ∈ N) : ∀ g : Ext f, ⁅g,u⁆ ∈ N := by
    let π := QuotientGroup.mk' N
    let C : Subgroup (Ext f) := (Subgroup.centralizer {π u}).comap π
    have cent (g : Ext f) : g ∈ C ↔ ⁅g,u⁆ ∈ N := by
      change π g ∈ Subgroup.centralizer {π u} ↔ _
      have one (a : Ext f) : π a = 1 ↔ a ∈ N := QuotientGroup.eq_one_iff a
      rw [← one, map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,
        Subgroup.mem_centralizer_singleton_iff]
      exact Iff.rfl
    have kc : (proj f).ker ≤ C := by
      intro k h'
      apply (cent _).mpr
      rw [← commutatorElement_inv]
      exact N.inv_mem (((mem_rest N k).mp (hk h')).2 u)
    intro g
    apply (cent _).mp
    exact ext C kc xs (fun x hx => (cent _).mpr (h x hx)) g (by rw [B.top]; exact Subgroup.mem_top _)
  constructor
  · intro h u hu
    obtain ⟨c,hc,hu⟩ := List.mem_flatMap.mp hu
    have hq : c ∈ series Q 2 := by rw [B.two]; exact Subgroup.subset_closure hc
    rw [← series_map (proj f) (proj_onto f)] at hq
    obtain ⟨z,hz,hzc⟩ := hq
    have r := (mem_rest N (sec f c)).mp (lift hk _ z hzc.symm (h hz))
    rcases List.mem_cons.mp hu with rfl | hu
    · exact r.1
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    exact r.2 _
  · intro h u hu
    have hq : u.x ∈ series Q 2 := by
      rw [← series_map (proj f) (proj_onto f)]
      exact ⟨u,hu,rfl⟩
    rw [B.two] at hq
    apply ext _ hk cs _ u hq
    intro c hc
    apply (mem_rest _ _).mpr
    refine ⟨h _ (List.mem_flatMap.mpr ⟨c,hc,List.mem_cons_self⟩),gen _ ?_⟩
    intro x hx
    apply h
    exact List.mem_flatMap.mpr ⟨c,hc,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩)⟩

theorem vanish_iff (B : Base xs cs) (I : Inv φ χ) (f : cocycles φ) :
    series (Ext f) 3 ≤ third f χ ↔ ∀ u ∈ samples f xs cs, χ u.a = 0 := by
  have hn := normal I f
  have h0 := generators B f _ (quiet I f (proj f).ker (fun _ hu => hu.1))
  have hz := h0.mp (to_ker B f)
  rw [generators B f _ (quiet I f _ le_rfl)]
  exact ⟨fun h u hu => (h u hu).2,fun h u hu => ⟨hz u hu,h u hu⟩⟩

#print axioms generators
#print axioms vanish_iff
end Gruppen2048.Fifth.ShortNextRank
