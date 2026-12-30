module

public import Gruppen2048.CubicWideColumns

/-! The numerical rank test including the affine obstruction. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Pairing

variable {d e h m : ℕ} {ps : Places} {A : Datum d e h}
  {rs ss gs zs : List ℕ} {bs : List (List ℕ)}

def systemWords (d e h m : ℕ) (ps : Places) (rs ss : List ℕ) (bs : List (List ℕ))
    (gs zs : List ℕ) : List ℕ :=
  differences h m ps gs zs ++ motions d e h m ps rs ss bs

theorem systemWords_span (hp : GoodPlaces d m ps) (hr : SolveRows hp A.s rs)
    (hs : SolutionColumns A ss bs) {P : First d} {Z : First h}
    (hg : DualColumns P gs) (hz : Encodes Z zs) :
    Submodule.span F (vectors (codec hp h) (systemWords d e h m ps rs ss bs gs zs)) =
      system A P Z := by
  rw [systemWords,vectors_append,Submodule.span_union,differences_span hp hg hz,
    motions_span hp hr hs]
  rfl

theorem rank_mem {V : Type} [AddCommGroup V] [Module F V] (C : V ≃ₗ[F] Vec m)
    (ws : List ℕ) (b : V) {w : ℕ} (hw : C b = unpack m w) :
    boundedRank m (w :: ws) = boundedRank m ws ↔ b ∈ Submodule.span F (vectors C ws) := by
  have hx : vectors C (w :: ws) = insert b (vectors C ws) := by
    ext x
    simp only [vectors,Set.mem_ofPred_eq,List.mem_cons,or_and_right,exists_or,exists_eq_left,
      ← hw,C.injective.eq_iff,Set.mem_insert_iff]
  have : Module.Finite F V := Module.Finite.equiv C.symm
  rw [vectors_rank C,vectors_rank C,hx]
  constructor
  · intro he
    have hl := Submodule.span_mono (R := F) (Set.subset_insert b (vectors C ws))
    rw [Submodule.eq_of_le_of_finrank_le hl he.le]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · intro hb
    rw [Submodule.span_insert_eq_span hb]

def linearValue (n : ℕ) (ws : List ℕ) := 2 ^ (n - boundedRank n ws)

def affineValue (n : ℕ) (ws : List ℕ) (w : ℕ) :=
  if boundedRank n (w :: ws) = boundedRank n ws then linearValue n ws else 0

variable (g : A.stabilizer)

theorem term_words (hp : GoodPlaces d m ps) (hr : SolveRows hp A.s rs)
    (hs : SolutionColumns A ss bs) (hg : DualColumns g.val.1 gs) (hz : Encodes g.val.2.2 zs)
    (b : Forms d h) (hb : A.Sends A g.val 0 b) {w : ℕ} (hw : codec hp h b = unpack (h*m) w) :
    A.term g = affineValue (h*m) (systemWords d e h m ps rs ss bs gs zs) w := by
  classical
  rw [term_rank A g b hb,affineValue]
  apply if_congr _ _ rfl
  · rw [rank_mem (codec hp h) _ b hw,systemWords_span hp hr hs hg hz]
  · rw [linearValue,vectors_rank (codec hp h),systemWords_span hp hr hs hg hz,
      (codec hp h).finrank_eq,Interval.finrank_vec_frames]

theorem term_words_fixed (hp : GoodPlaces d m ps) (hr : SolveRows hp A.s rs)
    (hs : SolutionColumns A ss bs) (hg : DualColumns g.val.1 gs) (hz : Encodes g.val.2.2 zs)
    (hf : ∃ x : A.space, g • x = x) :
    A.term g = linearValue (h*m) (systemWords d e h m ps rs ss bs gs zs) := by
  rw [term_fixed A g hf,linearValue,vectors_rank (codec hp h),systemWords_span hp hr hs hg hz,
    (codec hp h).finrank_eq,Interval.finrank_vec_frames]

#print axioms term_words
#print axioms term_words_fixed

end Gruppen2048.Binary.Third.Wide
