module

public import Gruppen2048.CubicFoldGrid

/-! Berechnung der gewichteten Summe für einen gegebenen Träger.
Die Liste ws erzeugt den Raum aus den Trägerbedingungen und dem Bild
der Bewegung. Für jeden Summanden wird ein einziger Rang berechnet. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {i m d k : ℕ} {ps : Places} {ts : List Test} {P : First d}
    {gs fs us ws as : List ℕ} {L K : Submodule F (Target d)}

def evalPiece (m i k n : ℕ) (fs ws as : List ℕ) (f : ℕ → ℕ → ℕ) (x r : ℕ) : ℕ :=
  2 ^ ((k+1)*m + i*m - boundedRank ((k+1)*m+n)
    (((rawWords m k fs as x ++ ws).map (fun z => catBits ((k+1)*m) z 0)) ++
      grid i m (midAt m k r f)))

theorem evalPiece_eq (hp : GoodPlaces d m ps) (ht : Covers d ts) (hg : DualColumns P gs)
    (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs)
    (B : Vec i ≃ₗ[F] L) (hb : BasisWords B us)
    (hw : ∀ w ∈ ws, w < 2^m)
    (hn : Plane.planeRestrictions P K = Submodule.span F (vectors (coeffCodec hp) ws))
    {A : First k} (ha : Encodes A as) (x r : ℕ) :
    evalPiece m i k (ts.length+m*(d+1)) fs ws as (checkAt d m ps ts gs fs us) x r =
      piece (changeCoeffs P 1) (Plane.planeRestrictions P K) A (unpack k x)
        (space P L) (sampleAt B k r) := by
  have hr := joined_words (coeffCodec hp) (checkPack hp ts) (checkPack_injective hp ht)
    (changeCoeffs P 1) (Plane.planeRestrictions P K) A x (rowAction B)
    (sampleAt B k r) (constraints P B) hf ha hw hn _
    (paramCol_range hp _) (mid_values hp ts hg hf B hb k r)
  have hc : Module.finrank F (Coeffs d) = m :=
    (coeffCodec hp).finrank_eq.trans (finrank_vec_frames m)
  rw [evalPiece,piece_matrix P B,hc,paramCol_dim hp,hr]

def evalBatch (m i k n : ℕ) (fs ws as : List ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  ((List.range (2^k)).map fun x =>
    ((List.range (2^(i*k))).map (evalPiece m i k n fs ws as f x)).sum).sum

theorem evalBatch_eq (hp : GoodPlaces d m ps) (ht : Covers d ts) (hg : DualColumns P gs)
    (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs)
    (B : Vec i ≃ₗ[F] L) (hb : BasisWords B us)
    (hw : ∀ w ∈ ws, w < 2^m)
    (hn : Plane.planeRestrictions P K = Submodule.span F (vectors (coeffCodec hp) ws))
    {A : First k} (ha : Encodes A as) [Fintype (Vec k →ₗ[F] Source L)] :
    evalBatch m i k (ts.length+m*(d+1)) fs ws as (checkAt d m ps ts gs fs us) =
      batch (changeCoeffs P 1) (Plane.planeRestrictions P K) (space P L) A := by
  rw [evalBatch,batch,unpack_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [sample_sum (sample B)]
  exact congrArg List.sum (List.map_congr_left fun r _ =>
    evalPiece_eq hp ht hg hf B hb hw hn ha x r)

def evalWeighted (m i k n : ℕ) (fs ws : List ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  ((inputRows k).map fun z => z.2 * evalBatch m i k n fs ws z.1 f).sum

theorem evalWeighted_eq (hp : GoodPlaces d m ps) (ht : Covers d ts) (hg : DualColumns P gs)
    (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs)
    (B : Vec i ≃ₗ[F] L) (hb : BasisWords B us)
    (hw : ∀ w ∈ ws, w < 2^m)
    (hn : Plane.planeRestrictions P K = Submodule.span F (vectors (coeffCodec hp) ws))
    (h0 : k ≠ 0) (h5 : k ≤ 5) [Fintype (Vec k →ₗ[F] Source L)] :
    evalWeighted m i k (ts.length+m*(d+1)) fs ws (checkAt d m ps ts gs fs us) =
      weighted (changeCoeffs P 1) (Plane.planeRestrictions P K) (space P L) (smallReps k) := by
  rw [evalWeighted,weighted,inputRows_eq h0 h5,List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left fun z hz => congrArg (z.2 * ·)
    (evalBatch_eq hp ht hg hf B hb hw hn (decode_encodes (inputRows_ok h0 h5 z hz)))

end Gruppen2048.Binary.Third.Pairing.Fold
