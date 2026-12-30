module

public import Gruppen2048.LayerRootRowSwitchSchedule
public import Gruppen2048.LayerSwitchFixed

/-! Divide the shears of a frame according to their extra top coordinates. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space

open Third Third.Pairing Third.Wide Start
open scoped Classical

attribute [local instance] Start.lowerGroup Start.restGroup
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1400000

variable {a : Frame 3 4 3 1} {P : First 3} {w : ℕ}

theorem parameter_count : Nat.card (Params 3 4 3 1) = 2^27 := by
  have hc (i j : ℕ) : Nat.card (Vec i →ₗ[F] Vec j) = 2^(i*j) := by
    rw [Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod,Module.finrank_linearMap,
      Module.finrank_fin_fun,Module.finrank_fin_fun]
  rw [Params,Nat.card_prod,Nat.card_prod,hc,hc,hc]
  decide +kernel

structure Word (a : Frame 3 4 3 1) (P : First 3) (w : ℕ) where
  model : Frame 3 4 3 1
  transfer : Link a model 1
  start : Start model.2
  stabilizes : P ∈ stab model
  top : V 1 ≃* V 1
  onTop : OnTop model P top
  width : ℕ
  proj : (Pair 3 → Vec 1) →ₗ[F] Vec width
  onto : Function.Surjective proj
  kernel : LinearMap.ker proj =
    J model.1.s 1 model.2.T model.2.C ⊔ LinearMap.range (deltaTop P top)
  next : Lower model.2 → Lower model.2
  offset : Lower model.2 → Pair 3 → Vec 1
  shift : Lower model.2 → Params 3 4 3 1 → Pair 3 → Vec 1
  move : ∀ x, ∃ t, Step (start.raw (x,t)).val
    (start.raw (next x,offset x + topLinear P top t)).val P
  translate : ∀ x p, lowerMap model.2 p = next x - x →
    start.Rebase (next x) x p (shift x p - offset x)
  bits : Params 3 4 3 1 → Vec w

namespace Word

variable (q : Word a P w)

abbrev Inputs := {v : Lower q.model.2 × Params 3 4 3 1 //
  goodPair q.proj v.1 (q.next v.1) (q.shift v.1) v.2}

def key (v : q.Inputs) := q.bits v.val.2

abbrev Part (c : Vec w) := Vec q.width × {v : q.Inputs // q.key v = c}

theorem whole : 2^q.width * Nat.card q.Inputs = 2^27 * Tall.counts a P := by
  let := Fintype.ofFinite (Lower q.model.2)
  let p : Sym q.model.2 := ⟨P,q.stabilizes⟩
  have hh := q.start.fixed_word p q.onTop q.proj q.onto q.kernel
    q.next q.offset q.shift q.move q.translate
  rw [parameter_count,Module.finrank_fin_fun] at hh
  rw [Motion.counts q.transfer (S := P) (by rw [one_mul,mul_one]),
    Tall.counts,dite_eq_left q.stabilizes]
  exact hh.symm

theorem pieces : (∑ c, Nat.card (q.Part c)) = 2^27 * Tall.counts a P := by
  have hc : Nat.card (Vec q.width) = 2^q.width := by
    rw [Nat.card_eq_fintype_card,vec_card]
  simp only [Part,Nat.card_prod,hc,← Finset.mul_sum]
  rw [← Nat.card_sigma,Nat.card_congr (Equiv.sigmaFiberEquiv q.key)]
  exact q.whole

end Word

#print axioms parameter_count
#print axioms Word.whole
#print axioms Word.pieces

end Space

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
