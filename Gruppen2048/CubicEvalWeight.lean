module

public import Gruppen2048.CubicRawWords
public import Gruppen2048.CubicSlackWords
public import Gruppen2048.CubicWordRank

/-! Berechnung eines Moments durch binäre Elimination. Die Eingaben sind
die Spaltenlisten der beiden Operatoren und Erzeuger der Unterräume. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

open Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] {k m : ℕ} {fs us ws as : List ℕ}

theorem raw_words (C : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V) (A : First k)
    (hf : Represents C f fs) (ha : Encodes A as) (x : ℕ) :
    values ((k+1)*m) (rawWords m k fs as x) = (flatten C k) ''
      {D : Blocks k V | ∃ (i : Fin k) (p : Fin m),
        raw f A (0 : Vec 0 →ₗ[F] Vec k) (unpack k x) (spoke i (C.symm (unit p))) = D} := by
  ext v
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,p,rfl⟩ := (rawWords_mem _ _ _ _ _ _).mp hy
    exact ⟨_,⟨i,p,rfl⟩,(raw_word C f A hf ha x i p).symm⟩
  · rintro ⟨D,⟨i,p,rfl⟩,rfl⟩
    exact ⟨_,(rawWords_mem _ _ _ _ _ _).mpr ⟨i,p,rfl⟩,raw_word C f A hf ha x i p⟩

theorem words_rank (C : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V) (A : First k)
    (hf : Represents C f fs) (ha : Encodes A as) (hu : ∀ a ∈ us, a < 2^m)
    (hw : ∀ a ∈ ws, a < 2^m) (x : ℕ) :
    boundedRank ((k+1)*m) (words m k fs us ws as x) =
      Module.finrank F (rawSpace f (Submodule.span F (vectors C us))
        (Submodule.span F (vectors C ws)) A (0 : Vec 0 →ₗ[F] Vec k) (unpack k x)) := by
  rw [← flatten_rank C,rawSpace,slack_span,raw_span C,← Submodule.span_union,
    Submodule.map_span,Set.image_union,boundedRank_eq,words,values_append,
    slack_words C k hu hw,raw_words C f A hf ha]

def evalWeight (m k : ℕ) (fs us ws as : List ℕ) : ℕ :=
  ((List.range (2^k)).map (fun x =>
    2^((k+1)*m - boundedRank ((k+1)*m) (words m k fs us ws as x)))).sum / 2^k

theorem evalWeight_eq [Module.Finite F V] (C : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V) (A : First k)
    (hf : Represents C f fs) (ha : Encodes A as) (hu : ∀ a ∈ us, a < 2^m)
    (hw : ∀ a ∈ ws, a < 2^m) (I N : Submodule F V)
    (hI : I = Submodule.span F (vectors C us)) (hN : N = Submodule.span F (vectors C ws))
    (hi : Stable f I) (h : I ≤ N) :
    evalWeight m k fs us ws as = weight f I hi N.dualAnnihilator A ⊥ := by
  have hv := C.finrank_eq.trans (finrank_vec_frames m)
  rw [weight_bot_rank f I N hi h A,unpack_sum,hv]
  subst I
  subst N
  simp only [evalWeight,words_rank C f A hf ha hu hw]

end Gruppen2048.Binary.Third.Pairing
