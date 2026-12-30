module

public import Gruppen2048.QuarticFlatJointFlagMotion
public import Gruppen2048.QuarticFlatJointPlanSplit

/-! Passing from the flag roots and their values to the sum over all flags. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

open Third.Pairing

variable {i : Fin d} {z : ℕ} {gs as : List ℕ}

variable {m : ℕ} {ps : Places} {f f' : Flags g r} {js js' : List ℕ}
    {J J' : Submodule F (Covec d)}

variable {ls : List (List ℕ)} {a b : ℕ}

open Gruppen2048.Chain.Forest

variable {rs : List PlaneMove} {ts : Trees}

theorem roots_mem {mv : ℕ → ℕ → ℕ} {n} {xs : List ℕ}
    (h : check mv n ts xs = true) : ∀ x ∈ ts.map Prod.fst, x ∈ xs := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
  have he : treeMask mv ts = listMask xs := h.2.2
  clear h
  intro x hx
  rw [← listMask_mem,← he]
  clear he
  induction ts with
  | nil => simp at hx
  | cons t ts ih =>
    change (2^t.1 ||| mask mv t.2 t.1 ||| treeMask mv ts).testBit x = true
    rw [Nat.testBit_or,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,Bool.or_eq_true,
      decide_eq_true_iff]
    rw [List.map_cons,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact Or.inl (Or.inl rfl)
    exact Or.inr (ih hx)

open scoped Classical in
noncomputable def flagAt (g : BasisChange d) (r k : ℕ) (ls : List (List ℕ)) (z : ℕ) :=
  if h : ∃ f : Flags g r, FlagWord ls f z then flagWeight k h.choose else 0

theorem flag_at (k : ℕ) (hz : FlagWord ls f z) :
    flagAt g r k ls z = flagWeight k f := by
  have h : ∃ f : Flags g r, FlagWord ls f z := ⟨f,hz⟩
  rw [flagAt,dite_eq_left h,FlagWord.unique h.choose_spec hz]

def keyCheck (d r : ℕ) (gs : List ℕ) (ls : List (List ℕ)) (rs : List PlaneMove) (ts : Trees) :=
  rs.all (goodPlaneMove d r gs ls) &&
    check (fun j => moveIndex d rs[j]!) rs.length ts (keys d r gs ls)

def IndexScore (d r k : ℕ) (gs : List ℕ) (ls : List (List ℕ)) (x : ℕ) :=
  FlagScore d r k gs (x % 2^d) ls[x / 2^d]!

theorem index_values (h : Catalog d r ls) (hg : DualColumns g gs) {xs vs}
    (hm : ∀ x ∈ xs, x ∈ keys d r gs ls) (hv : List.Forall₂ (IndexScore d r k gs ls) xs vs) :
    xs.map (flagAt g r k ls) = vs := by
  induction hv with
  | nil => rfl
  | @cons x y xs vs hx _ ih =>
    obtain ⟨f,hf⟩ := (keys_mem h hg x).mp (hm _ List.mem_cons_self)
    rw [List.map_cons,flag_at k hf,hx g f hg hf.1 (FlagWord.span h hf),
      ih (fun z hz => hm z (List.mem_cons_of_mem _ hz))]

def FlagSum (d r k : ℕ) (gs : List ℕ) (n : ℕ) :=
  ∀ (g : BasisChange d), DualColumns g gs → tally (flagWeight (g := g) (r := r) k) = n

theorem flag_sum (h : Catalog d r ls) (rs : List PlaneMove) (ts : Trees)
    (hc : keyCheck d r gs ls rs ts = true) {xs vs : List ℕ} (ht : ts.map Prod.fst = xs)
    (hv : List.Forall₂ (IndexScore d r k gs ls) xs vs) {n : ℕ}
    (hn : total ts vs = n) : FlagSum d r k gs n := by
  intro g hg
  rw [keyCheck,Bool.and_eq_true] at hc
  subst xs
  rw [← hn,← index_values h hg (roots_mem hc.2) hv]
  refine orbit_tally (FlagWord ls) (keys_nodup d r gs ls) (keys_length h hg)
    (fun _ _ _ => FlagWord.index h) (keys_mem h hg) hc.2 _ _
    (fun _ _ hx => (flag_at k hx).symm) ?_
  intro j hj f x hx
  have hj' : rs[j]! ∈ rs := by rw [getElem!_pos rs j hj]; exact List.getElem_mem _
  exact flag_motion h hg k (List.all_eq_true.mp hc.1 _ hj') hx

set_option Elab.async false in
#print axioms flag_sum

end Gruppen2048.Binary.Fourth.Flat.Joint
