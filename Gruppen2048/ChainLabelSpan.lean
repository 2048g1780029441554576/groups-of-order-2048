module

public import Gruppen2048.ChainManyTable

/-! # Die festen Label als Spann weniger Codes -/

@[expose] public section

namespace Gruppen2048.Chain.Many

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold Gruppen2048.Chain.Cell

variable {d k m : ℕ}

def Lin (f : ℕ → ℕ) : Prop := ∀ a b, f (a ^^^ b) = f a ^^^ f b

theorem Lin.zero {f : ℕ → ℕ} (h : Lin f) : f 0 = 0 := by
  have := h 0 0
  rwa [Nat.xor_self,Nat.xor_self] at this

theorem swap_xor (a b c e : ℕ) : (a ^^^ b) ^^^ (c ^^^ e) = (a ^^^ c) ^^^ (b ^^^ e) := by
  rw [Nat.xor_assoc,Nat.xor_assoc,← Nat.xor_assoc b c e,Nat.xor_comm b c,Nat.xor_assoc c b e]

theorem Lin.xor {f g : ℕ → ℕ} (hf : Lin f) (hg : Lin g) : Lin fun z => f z ^^^ g z := fun a b => by
  dsimp only
  rw [hf,hg,swap_xor]

theorem Lin.comp {f g : ℕ → ℕ} (hf : Lin f) (hg : Lin g) : Lin fun z => f (g z) := fun a b => by
  dsimp only
  rw [hg,hf]

theorem lin_apply : ∀ xs : List ℕ, Lin (applyBits xs)
  | [] => fun _ _ => (Nat.xor_self 0).symm
  | c::cs => fun a b => by
    rw [applyBits,applyBits,applyBits,Nat.shiftRight_xor_distrib,lin_apply cs,Nat.testBit_xor,swap_xor]
    congr 1
    cases a.testBit 0 <;> cases b.testBit 0 <;> simp

theorem lin_digit (d j : ℕ) : Lin fun z => z / (2^d)^j % 2^d := fun a b => by
  dsimp only
  rw [← pow_mul,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem lin_list (g : ℕ → ℕ → ℕ) (hg : ∀ j, Lin (g j)) : ∀ (l : List ℕ) (a : ℕ), Lin fun z => applyBits (l.map fun j => g j z) a
  | [], _ => fun _ _ => (Nat.xor_self 0).symm
  | j::l, a => fun x y => by
    have h := lin_list g hg l (a >>> 1) x y
    dsimp only at h ⊢
    rw [List.map_cons,List.map_cons,List.map_cons,applyBits,applyBits,applyBits,h,hg j,swap_xor]
    congr 1
    cases a.testBit 0 <;> simp

theorem lin_fold (g : ℕ → ℕ → ℕ) (hg : ∀ j, Lin (g j)) : ∀ l : List ℕ, Lin fun z => l.foldr (fun j t => g j z ^^^ t) 0
  | [] => fun _ _ => (Nat.xor_self 0).symm
  | j::l => (hg j).xor (lin_fold g hg l)

theorem lin_ext {f g : ℕ → ℕ} (hf : Lin f) (hg : Lin g) : ∀ n : ℕ, (∀ i < n, f (2^i) = g (2^i)) → ∀ z < 2^n, f z = g z
  | 0, _, z, hz => by
    have : z = 0 := by rw [pow_zero] at hz; omega
    rw [this,hf.zero,hg.zero]
  | n+1, h, z, hz => by
    have ih := lin_ext hf hg n fun i hi => h i (Nat.lt_succ_of_lt hi)
    by_cases hb : z < 2^n
    · exact ih z hb
    · have ht : z.testBit n = true := by
        by_contra hc
        refine hb (Nat.lt_pow_two_of_testBit z fun i hi => ?_)
        rcases Nat.eq_or_lt_of_le hi with e | e
        · rw [← e]; exact Bool.eq_false_iff.mpr hc
        · exact Nat.testBit_lt_two_pow (hz.trans_le (Nat.pow_le_pow_right (by decide) e))
      have hl : z ^^^ 2^n < 2^n := by
        refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
        rw [Nat.testBit_xor,Nat.testBit_two_pow]
        rcases Nat.eq_or_lt_of_le hi with e | e
        · rw [← e,ht,decide_eq_true rfl]; rfl
        · rw [Nat.testBit_lt_two_pow (hz.trans_le (Nat.pow_le_pow_right (by decide) e)),decide_eq_false (by omega)]; rfl
      have e : z = (z ^^^ 2^n) ^^^ 2^n := by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
      rw [e,hf,hg,ih _ hl,h n (Nat.lt_succ_self n)]

/-- Abweichung von der Festigkeit in Stelle j. -/
def defect (d k : ℕ) (gs as : List ℕ) (j z : ℕ) : ℕ := applyBits gs (z / (2^d)^j % 2^d) ^^^ applyBits (digits d k z) as[j]!

theorem lin_defect (gs as : List ℕ) (j : ℕ) : Lin (defect d k gs as j) :=
  ((lin_apply gs).comp (lin_digit d j)).xor (lin_list (fun j z => z / (2^d)^j % 2^d) (lin_digit d) _ _)

theorem labelOk_iff (gs as : List ℕ) (z : ℕ) : labelOk k gs as (digits d k z) = true ↔ ∀ j < k, defect d k gs as j z = 0 := by
  rw [labelOk,List.all_eq_true]
  constructor
  · intro h j hj
    have h1 := beq_iff_eq.mp (h j (List.mem_range.mpr hj))
    rw [digits_get d z ⟨j,hj⟩] at h1
    rw [defect,h1,Nat.xor_self]
  · intro h j hj
    have hj := List.mem_range.mp hj
    rw [beq_iff_eq,digits_get d z ⟨j,hj⟩]
    have h1 := h j hj
    rw [defect] at h1
    rw [← Nat.xor_zero (applyBits gs _),← Nat.xor_self (applyBits (digits d k z) as[j]!),← Nat.xor_assoc,h1,Nat.zero_xor]

/-- Rückgewinnung der Pivotstellen aus den Abweichungen. -/
def back (d k : ℕ) (gs as : List ℕ) (rs : List (List ℕ)) (z : ℕ) : ℕ :=
  (List.range k).foldr (fun j t => applyBits rs[j]! (defect d k gs as j z) ^^^ t) 0

def labelSpan (bs : List ℕ) : List ℕ := (List.range (2^bs.length)).map (applyBits bs)

def spanOk (d k : ℕ) (gs as bs cs : List ℕ) (rs : List (List ℕ)) : Bool :=
  (bs.all fun x => decide (x < 2^(d*k))) && ((cs.all fun x => decide (x < 2^bs.length)) &&
  (((List.range (d*k)).all fun i => applyBits bs (applyBits cs (2^i)) ^^^ back d k gs as rs (2^i) == 2^i) &&
  (((List.range bs.length).all fun i => applyBits cs (applyBits bs (2^i)) == 2^i) &&
  ((List.range bs.length).all fun i => (List.range k).all fun j => defect d k gs as j (applyBits bs (2^i)) == 0))))

theorem lin_id : Lin fun z => z := fun _ _ => rfl

theorem span_perm {gs as bs cs : List ℕ} {rs : List (List ℕ)} (h : spanOk d k gs as bs cs rs = true) :
    (labelSpan bs).Perm (labelList d k gs as) := by
  simp only [spanOk,Bool.and_eq_true] at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have hb : ∀ x, applyBits bs x < 2^(d*k) := applyBits_lt fun x hx => of_decide_eq_true (List.all_eq_true.mp h1 x hx)
  have hc : ∀ x, applyBits cs x < 2^bs.length := applyBits_lt fun x hx => of_decide_eq_true (List.all_eq_true.mp h2 x hx)
  have g3 := lin_ext (((lin_apply bs).comp (lin_apply cs)).xor
    (lin_fold (fun j z => applyBits rs[j]! (defect d k gs as j z)) (fun j => (lin_apply _).comp (lin_defect gs as j)) (List.range k))) lin_id (d*k)
    fun i hi => beq_iff_eq.mp (List.all_eq_true.mp h3 i (List.mem_range.mpr hi))
  have g4 := lin_ext ((lin_apply cs).comp (lin_apply bs)) lin_id bs.length
    fun i hi => beq_iff_eq.mp (List.all_eq_true.mp h4 i (List.mem_range.mpr hi))
  refine (List.perm_ext_iff_of_nodup ?_ (labelList_nodup gs as)).mpr fun z => ?_
  · refine List.Nodup.map_on (fun x hx y hy e => ?_) List.nodup_range
    rw [← g4 x (List.mem_range.mp hx),← g4 y (List.mem_range.mp hy)]
    exact congrArg (applyBits cs) e
  · rw [labelSpan,List.mem_map,labelList,List.mem_filter,List.mem_range,labelOk_iff,← pow_mul]
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨hb x,fun j hj => ?_⟩
      exact lin_ext (g := fun _ => 0) ((lin_defect gs as j).comp (lin_apply bs)) (fun _ _ => (Nat.xor_self 0).symm) bs.length
        (fun i hi => beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h5 i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))) x (List.mem_range.mp hx)
    · rintro ⟨hz,h⟩
      refine ⟨applyBits cs z,List.mem_range.mpr (hc z),?_⟩
      have h0 : ∀ l : List ℕ, (∀ j ∈ l, j < k) → l.foldr (fun j t => applyBits rs[j]! (defect d k gs as j z) ^^^ t) 0 = 0 := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons j l ih =>
          intro hl
          rw [List.foldr_cons,ih fun i hi => hl i (List.mem_cons_of_mem _ hi),h j (hl j List.mem_cons_self),(lin_apply _).zero]; rfl
      have := g3 z hz
      rwa [h0 _ fun j hj => List.mem_range.mp hj,Nat.xor_zero] at this

theorem listMask_perm {X Y : List ℕ} (h : X.Perm Y) : Forest.listMask X = Forest.listMask Y :=
  h.foldr_eq' (fun x _ y _ a => Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_or]
    cases (2^x).testBit i <;> cases (2^y).testBit i <;> rfl) 0

theorem check_perm {mv : ℕ → ℕ → ℕ} {M : ℕ} {rs : List (ℕ × Forest.Tr)} {X Y : List ℕ} (h : X.Perm Y) :
    Forest.check mv M rs X = Forest.check mv M rs Y := by rw [Forest.check,Forest.check,h.length_eq,listMask_perm h]

/-- Wie `rowCheck`, aber mit dem Spann statt der gefilterten Liste. -/
def spanRow (d k : ℕ) (px gs as bs : List ℕ) (x : ℕ) (rs : List Motion) (ts : List (ℕ × Forest.Tr)) : Bool :=
  (linePairs d gs).contains (x / 2^d,x % 2^d) && (rs.all (motionOk d k px as) && (rs.all (holds (x / 2^d) (x % 2^d)) &&
    Forest.check (fun i z => moveLabel d k (rs[i]!).2.1 (rs[i]!).2.2 z) rs.length ts (labelSpan bs)))

theorem span_row {px gs as bs cs : List ℕ} {ls : List (List ℕ)} (h : spanOk d k gs as bs cs ls = true) {x : ℕ} {rs : List Motion}
    {ts : List (ℕ × Forest.Tr)} (hc : spanRow d k px gs as bs x rs ts = true) : rowCheck d k px gs as x rs ts = true := by
  rw [spanRow,check_perm (span_perm h)] at hc
  exact hc

end Gruppen2048.Chain.Many
