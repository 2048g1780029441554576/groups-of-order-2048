module

public import Gruppen2048.CubicFoldPiece

/-! Die ausführbare Zählformel für alle Tensoren mit Bild in L
und Trägerbedingungen aus K. Die Terme mit positiver Lücke teilen sich
genau durch die Gruppengröße und die beiden Zweierpotenzen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {i m d k : ℕ} {ps : Places} {ts : List Test} {P : First d}
    {gs fs us ws : List ℕ} {L K : Submodule F (Target d)}

def evalBelow (d m i k : ℕ) (ps : Places) (ts : List Test) (gs fs us ws : List ℕ) : ℕ :=
  if k = 0 then 2 ^ (evalDim d m i ps ts gs fs us + (m - boundedRank m ws))
  else evalWeighted m i k (ts.length + m*(d+1)) fs ws (checkAt d m ps ts gs fs us)
    / (2^(k*i) * 2^k) / frames k k

theorem evalBelow_eq (hp : GoodPlaces d m ps) (ht : Covers d ts) (hg : DualColumns P gs)
    (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs)
    (B : Vec i ≃ₗ[F] L) (hb : BasisWords B us)
    (hw : ∀ w ∈ ws, w < 2^m)
    (hn : Plane.planeRestrictions P K = Submodule.span F (vectors (coeffCodec hp) ws))
    (h : L ≤ K) (h5 : k ≤ 5) :
    evalBelow d m i k ps ts gs fs us ws = below P L K k := by
  unfold evalBelow
  split
  next hz =>
    subst k
    have hc : Module.finrank F (Coeffs d) = m :=
      (coeffCodec hp).finrank_eq.trans (finrank_vec_frames m)
    have ht' := Subspace.finrank_add_finrank_dualAnnihilator_eq (Plane.planeRestrictions P K)
    rw [below_zero,evalDim_eq hp ht hg hf B hb,vectors_rank (coeffCodec hp),← hn,
      ← hc,← ht',Nat.add_sub_cancel_left]
  next hz =>
    let := Fintype.ofEquiv (Vec (i*k)) (sampleEquiv (sample B) k).symm
    have hi : Module.finrank F L = i := B.symm.finrank_eq.trans (finrank_vec_frames i)
    have pos : 0 < frames k k := by
      let := finite_basis k
      rw [← basis_count]
      exact Nat.card_pos
    rw [evalWeighted_eq hp ht hg hf B hb hw hn hz h5,← below_sum P L K h k hz h5,hi,
      Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)),
      Nat.mul_div_cancel _ pos]

end Gruppen2048.Binary.Third.Pairing.Fold
