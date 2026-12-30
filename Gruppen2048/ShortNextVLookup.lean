module
public import Gruppen2048.ShortNextLayer

@[expose] public section
namespace Gruppen2048.PC.ShortNextV
open Mark
set_option maxRecDepth 65536

def Pairs (cs : List LinePair) (u : LinePair) : Prop :=
  u = (0,0) ∨ u ∈ pairSums cs

def plusPair (a b : LinePair) : LinePair := (a.1 ^^^ b.1,a.2 ^^^ b.2)

private theorem pairs_keep {cs : List LinePair} (a : LinePair) {u : LinePair}
    (h : Pairs cs u) : Pairs (a :: cs) u := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_append_left _ h : u ∈ pairSums cs ++ _)

private theorem pairs_step {cs : List LinePair} (a : LinePair) {u : LinePair}
    (h : Pairs cs u) : Pairs (a :: cs) (plusPair a u) := by
  apply Or.inr
  rw [pairSums]
  apply List.mem_append_right
  rcases h with rfl | h
  · simp [plusPair]
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u,h,rfl⟩)

theorem pairs_sum {cs ds : List LinePair} {u v : LinePair}
    (hu : Pairs cs u) (hv : Pairs ds v) : Pairs (cs ++ ds) (plusPair u v) := by
  induction cs generalizing u with
  | nil =>
    have : u = (0,0) := by simpa [Pairs, pairSums] using hu
    subst u
    simpa [plusPair] using hv
  | cons a cs ih =>
    rw [List.cons_append]
    rcases hu with rfl | hu
    · exact pairs_keep _ (ih (Or.inl rfl))
    rw [pairSums] at hu
    rcases List.mem_append.mp hu with hm | hm
    · exact pairs_keep _ (ih (Or.inr hm))
    rcases List.mem_cons.mp hm with rfl | hm
    · exact pairs_step _ (by simpa [plusPair] using ih (u := (0,0)) (Or.inl rfl))
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    simpa only [plusPair, Nat.xor_assoc] using pairs_step a (ih (Or.inr hq))

def digit (w i : ℕ) := (w >>> (15*i)) % 32768
def slot (w pos i : ℕ) : LinePair := (i <<< pos,digit w i)
def bank (cs : List LinePair) (w pos : ℕ) : Bool :=
  (List.range 32).all fun i => (slot w pos i == (0,0)) || (pairSums cs).contains (slot w pos i)

theorem bank_sound {cs : List LinePair} {w pos : ℕ} (h : bank cs w pos = true) (x : ℕ) :
    Pairs cs (slot w pos (x % 32)) := by
  have hh := List.all_eq_true.mp h (x % 32) (List.mem_range.mpr (Nat.mod_lt x (by decide)))
  simpa only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, Pairs] using hh

def tab (a b c : ℕ) : Journey.Action := fun x =>
  let t := plusPair (slot a 0 (x%32))
    (plusPair (slot b 5 ((x >>> 5)%32)) (slot c 10 ((x >>> 10)%32)))
  if x = 0 then none else if t.1 = x then some t.2 else none

theorem tab_sound {xs ys zs : List LinePair} {a b c : ℕ}
    (ha : bank xs a 0 = true) (hb : bank ys b 5 = true) (hc : bank zs c 10 = true) :
    Journey.Verified (tab a b c) (pairSums (xs ++ (ys ++ zs))) := by
  intro x y he
  let t := plusPair (slot a 0 (x%32))
    (plusPair (slot b 5 ((x >>> 5)%32)) (slot c 10 ((x >>> 10)%32)))
  have ht : Pairs (xs ++ (ys ++ zs)) t :=
    pairs_sum (bank_sound ha x) (pairs_sum (bank_sound hb (x >>> 5)) (bank_sound hc (x >>> 10)))
  change (if x = 0 then none else if t.1 = x then some t.2 else none) = some y at he
  split at he
  · contradiction
  next hx =>
    split at he
    next ht1 =>
      have ht2 := Option.some.inj he
      rw [← ht1, ← ht2]
      rcases ht with h | h
      · exact (hx (ht1.symm.trans (congrArg Prod.fst h))).elim
      · exact h
    · contradiction

#print axioms tab_sound
end Gruppen2048.PC.ShortNextV
