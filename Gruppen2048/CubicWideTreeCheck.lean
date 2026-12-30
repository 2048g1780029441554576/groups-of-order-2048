module

public import Gruppen2048.CubicWideTreeEdge

/-! A table stores partial sums for every possible remaining number
of action columns. Kernels check both the local ranks and the transitions. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment.Tree

open Pairing

variable {d m h e sg n : ℕ} {ps : Places} {next : Bank} {tt : List (List ℕ)}

def step (next : Bank) (a : Entry) (es : List Edge) (j : ℕ) :=
  2^a.ws.length * (a.counts[j]! + (es.map fun u => (next.read u.index).counts[j]!).sum)

def check (d m h e sg n : ℕ) (tt : List (List ℕ)) (next : Bank)
    (a : Entry) (ks : List ℕ) (es : List Edge) : Bool :=
  decide (a.ws.length ≤ d) &&
  Nat.beq a.counts[0]! (2^(m*e - bitRank (momentWords d h e tt (sg::a.ws)))) &&
  (n == 0 || (decide (GoodMatrix (h*e) (a.ws ++ ks)) &&
    (reps ks == 0 :: es.map Edge.x) && es.all (edgeOk h e sg next a.ws) &&
    (List.range n).all fun j => Nat.beq a.counts[j+1]! (step next a es j)))

def checked (d m h e sg n : ℕ) (tt : List (List ℕ)) (next : Bank) : Bank → Bool
  | .point a ks es => check d m h e sg n tt next a ks es
  | .join _ l r => checked d m h e sg n tt next l && checked d m h e sg n tt next r

theorem space_zero (h e : ℕ) (ws : List ℕ) : space h e (0::ws) = space h e ws := by
  rw [space_cons,squareOf,unpack_zero,map_zero,Submodule.span_zero_singleton,sup_bot_eq]

theorem check_sound (hp : GoodPlaces d m ps) (ht : wideTable d h ps = tt)
    (hn : n ≠ 0 → Verified d h e sg (n-1) next) {a : Entry} {ks : List ℕ} {es : List Edge}
    (hok : check d m h e sg n tt next a ks es = true) : Valid d h e sg n a := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    Nat.beq_eq,List.all_eq_true,List.mem_range] at hok
  obtain ⟨⟨hl,hr⟩,hx⟩ := hok
  intro j hj
  induction j with
  | zero =>
    have he : LinearMap.range (actionOf d h e a.ws) = space h e a.ws := actionOf_range hl
    rw [grow,← he,leaf_range,rowCount_rank hp,ht,hr]
  | succ j ih =>
    have hy : n ≠ 0 := by omega
    obtain ⟨⟨⟨hb,hk⟩,he⟩,hs⟩ := hx.resolve_left hy
    rw [hs j hj,step,grow_split _ hb,hk,List.map_cons,List.sum_cons,space_zero,
      ih (by omega),List.map_map]
    congr 2
    exact congrArg List.sum (List.map_congr_left fun u hu =>
      edge_sound (hn hy) (he u hu) (by omega))

theorem checked_sound (hp : GoodPlaces d m ps) (ht : wideTable d h ps = tt)
    (hn : n ≠ 0 → Verified d h e sg (n-1) next) (b : Bank)
    (hok : checked d m h e sg n tt next b = true) : Verified d h e sg n b := by
  induction b with
  | point a ks es => exact fun _ => check_sound hp ht hn (a := a) (ks := ks) (es := es) hok
  | join k l r ihl ihr =>
    rw [checked,Bool.and_eq_true] at hok
    exact Verified.join k (ihl hok.1) (ihr hok.2)

theorem action_of_verified {b : Bank} (hb : Verified d h e sg d b)
    (he : (b.read 0).ws = []) : actionSum d (squareOf h e sg) = (b.read 0).counts[d]! := by
  rw [hb 0 d le_rfl,he,actionSum_grow,space_eq]
  simp

#print axioms checked_sound
#print axioms action_of_verified

end Gruppen2048.Binary.Third.Moment.Tree
