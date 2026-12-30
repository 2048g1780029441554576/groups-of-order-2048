module

public import Gruppen2048.ChainManyTable

/-! # Siebprüfung entlang wachsender Unterräume und Zerlegung eines Labelwerts -/

@[expose] public section

namespace Gruppen2048.Chain.Many

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold Gruppen2048.Chain.Cell

variable {d k m : ℕ}

def sieveTest (k : ℕ) (as : List ℕ) (ls : List (List ℕ × ℤ)) (M : ℕ) : Bool :=
  !closedMask k as M || (ls.map fun p => if p.1.all M.testBit then p.2 else 0).sum == if M == 1 then 1 else 0

/-- Die Maske von M ∪ (M+v). -/
def grow (k M v : ℕ) : ℕ := pack (fun a => M.testBit a || M.testBit (a ^^^ v)) (List.range (2^k))

/-- Rechnet M erst aus, bevor es weitergereicht wird. -/
def force (M : ℕ) (f : ℕ → Bool) : Bool := match M with
  | 0 => f 0
  | n+1 => f (n+1)

theorem force_eq (M : ℕ) (f : ℕ → Bool) : force M f = f M := by cases M <;> rfl

def chain (k : ℕ) (test : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, M, _ => test M
  | n+1, M, last => test M && (List.range (2^k)).all fun v => decide (v ≤ last) || (M.testBit v || force (grow k M v) fun M' => chain k test n M' v)

def IsMask (D : Submodule F (Vec k)) (M : ℕ) : Prop := M < 2^(2^k) ∧ ∀ v < 2^k, (M.testBit v = true ↔ unpack k v ∈ D)

theorem isMask_unique {D : Submodule F (Vec k)} {M N : ℕ} (h : IsMask D M) (h' : IsMask D N) : M = N := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 2^k
  · exact Bool.eq_iff_iff.mpr ((h.2 i hi).trans (h'.2 i hi).symm)
  · have h2 : 2^(2^k) ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (h.1.trans_le h2),Nat.testBit_lt_two_pow (h'.1.trans_le h2)]

theorem grow_mask {S : Submodule F (Vec k)} {M v : ℕ} (h : IsMask S M) (hv : v < 2^k) :
    IsMask (S ⊔ Submodule.span F {unpack k v}) (grow k M v) := by
  constructor
  · have := pack_bound (fun a => M.testBit a || M.testBit (a ^^^ v)) (List.range (2^k))
    rwa [List.length_range] at this
  · intro a ha
    have ha' : a < (List.range (2^k)).length := by rw [List.length_range]; exact ha
    rw [grow,pack_bit _ ha',getElem!_pos (List.range (2^k)) a ha',List.getElem_range,Bool.or_eq_true,h.2 a ha,
      h.2 _ (Nat.xor_lt_two_pow ha hv),unpack_xor,Submodule.mem_sup]
    constructor
    · rintro (h1 | h1)
      · exact ⟨_,h1,0,Submodule.zero_mem _,add_zero _⟩
      · exact ⟨_,h1,_,Submodule.mem_span_singleton_self _,by rw [add_assoc,add_same,add_zero]⟩
    · rintro ⟨s,hs,t,ht,e⟩
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ht
      rcases dich c with r | r
      · left; rw [← e,r,zero_smul,add_zero]; exact hs
      · right; rw [← e,r,one_smul,add_assoc,add_same,add_zero]; exact hs

theorem chain_ok {D : Submodule F (Vec k)} {N : ℕ} (hN : IsMask D N) (test : ℕ → Bool) :
    ∀ (n M last : ℕ) (S : Submodule F (Vec k)), S ≤ D → IsMask S M → (∀ v < 2^k, unpack k v ∈ D → unpack k v ∉ S → last < v) →
      k ≤ Module.finrank F S + n → chain k test n M last = true → test N = true := by
  intro n
  induction n with
  | zero =>
    intro M last S hS hM _ hk hc
    have h1 : S = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have h2 := S.finrank_le
      rw [Module.finrank_fin_fun] at h2 ⊢; omega)
    have h2 : D = S := le_antisymm (h1 ▸ le_top) hS
    subst h2
    rw [isMask_unique hN hM]; exact hc
  | succ n ih =>
    intro M last S hS hM hl hk hc
    rw [chain,Bool.and_eq_true] at hc
    by_cases hD : D ≤ S
    · obtain rfl := le_antisymm hD hS
      rw [isMask_unique hN hM]; exact hc.1
    · have hex : ∃ v, v < 2^k ∧ unpack k v ∈ D ∧ unpack k v ∉ S := by
        obtain ⟨w,h1,h2⟩ := Set.not_subset.mp hD
        obtain ⟨i,rfl⟩ := (unpack_bijective k).2 w
        exact ⟨i.val,i.isLt,h1,h2⟩
      classical
      obtain ⟨h1,h2,h3⟩ := Nat.find_spec hex
      have hmin : ∀ v, v < 2^k → unpack k v ∈ D → unpack k v ∉ S → Nat.find hex ≤ v := fun v a b c => Nat.find_min' hex ⟨a,b,c⟩
      generalize Nat.find hex = v at h1 h2 h3 hmin
      have h4 := List.all_eq_true.mp hc.2 v (List.mem_range.mpr h1)
      have h5 : M.testBit v = false := Bool.eq_false_iff.mpr fun h => h3 ((hM.2 v h1).mp h)
      rw [decide_eq_false (not_le.mpr (hl v h1 h2 h3)),h5,Bool.false_or,Bool.false_or,force_eq] at h4
      refine ih _ v (S ⊔ Submodule.span F {unpack k v}) (sup_le hS ((Submodule.span_singleton_le_iff_mem _ _).mpr h2)) (grow_mask hM h1) ?_ ?_ h4
      · intro w a b c
        refine lt_of_le_of_ne (hmin w a b fun h => c (Submodule.mem_sup_left h)) ?_
        rintro rfl
        exact c (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      · rw [Submodule.finrank_sup_span_singleton h3]; omega

def sieveTree (k : ℕ) (as : List ℕ) (ls : List (List ℕ × ℤ)) : Bool :=
  (ls.all fun p => p.1.all fun x => decide (x < 2^k)) && chain k (sieveTest k as ls) k 1 0

/-- Die kurze Prüfung genügt für das Sieb. -/
theorem sieve_tree {A : First k} {as : List ℕ} (ha : Encodes A as) {ls : List (List ℕ × ℤ)} (h : sieveTree k as ls = true) :
    Sieve A ls := by
  rw [sieveTree,Bool.and_eq_true] at h
  refine sieve_masks ha h.1 fun D N hN => ?_
  refine chain_ok (D := D) hN (sieveTest k as ls) k 1 0 ⊥ bot_le ⟨?_,?_⟩ ?_ (by omega) h.2
  · exact Nat.one_lt_two_pow (Nat.two_pow_pos k).ne'
  · intro v hv
    have h1 : (1:ℕ) = 2^0 := rfl
    rw [h1,Nat.testBit_two_pow,decide_eq_true_iff,Submodule.mem_bot]
    constructor
    · rintro rfl; exact unpack_zero k
    · intro h2; exact (unpack_bounded_inj hv (Nat.two_pow_pos k) (h2.trans (unpack_zero k).symm)).symm
  · intro v _ _ h2
    refine Nat.pos_of_ne_zero fun e => h2 ?_
    rw [e,unpack_zero]; exact Submodule.zero_mem _

/-! ## Zerlegung eines Labelwerts über y -/

def level (d m k : ℕ) (ps : Places) (gs as : List ℕ) (ls : List (List ℕ × ℤ)) (x z y c : ℕ) : ℤ :=
  let ts := tests d
  let fs := coeffWords ps gs
  let us := digits d k z
  let C := x / 2^d
  let W := groundWords d m ps fs C us
  let r := boundedRank m W
  let Q := lineWord ps C (x % 2^d)
  let e := if C = 0 then d else d-1
  (((List.range (2^k)).drop y).take c |>.map fun y => (ls.map fun p =>
    p.2 * 2^(k*m+(d+k)+(m+(r+p.1.length)) - boundedRank (ts.length + (wid m k + (d + (m + wid m p.1.length))))
      (columns d m k ps ts gs fs as C Q us W y p.1) - e)).sum).sum

def upper (d m k : ℕ) (ps : Places) (gs as : List ℕ) (ls : List (List ℕ × ℤ)) (x z y : ℕ) : ℤ := level d m k ps gs as ls x z y (2^k)

theorem level_step (ps : Places) (gs as : List ℕ) (ls : List (List ℕ × ℤ)) (x z y c : ℕ) {v w : ℤ}
    (hv : level d m k ps gs as ls x z y c = v) (hw : upper d m k ps gs as ls x z (y+c) = w) : upper d m k ps gs as ls x z y = v + w := by
  have full : ∀ y, ((List.range (2^k)).drop y).take (2^k) = (List.range (2^k)).drop y := fun y =>
    List.take_of_length_le (by rw [List.length_drop,List.length_range]; exact Nat.sub_le _ _)
  rw [← hv,← hw]
  unfold upper level
  dsimp only
  rw [full,full,← List.drop_drop,← List.sum_append,← List.map_append,List.take_append_drop]

theorem level_end (ps : Places) (gs as : List ℕ) (ls : List (List ℕ × ℤ)) (x z : ℕ) : upper d m k ps gs as ls x z (2^k) = 0 := by
  unfold upper level
  dsimp only
  rw [List.drop_eq_nil_of_le (by rw [List.length_range]),List.take_nil]; rfl

theorem level_value {ps : Places} {gs as : List ℕ} {ls : List (List ℕ × ℤ)} {x z : ℕ} {v w : ℤ}
    (hv : upper d m k ps gs as ls x z 0 = v)
    (hw : 2^(m - boundedRank m (groundWords d m ps (coeffWords ps gs) (x / 2^d) (digits d k z))) * v = w) :
    labelValue d m k ps gs as ls x z = w := by
  rw [← hw,← hv]
  unfold upper level labelValue worthCell
  dsimp only
  rw [List.drop_zero,List.take_of_length_le (by rw [List.length_range])]

end Gruppen2048.Chain.Many
