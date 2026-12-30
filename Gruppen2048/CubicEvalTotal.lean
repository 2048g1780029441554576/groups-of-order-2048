module

public import Gruppen2048.CubicLineBits

/-! Eine Auswertung für die möglichen Lücken null bis fünf.
Die Konjugationsklassen und ihre Gewichte stammen aus der
bereits geprüften Rechnung für Klasse zwei. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

open Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V] {k m : ℕ} {fs us ws : List ℕ}

def inputRows : ℕ → List (List ℕ × ℕ)
  | 1 => matrices1.zip weights1
  | 2 => matrices2.zip weights2
  | 3 => matrices3.zip weights3
  | 4 => matrices4.zip weights4
  | 5 => matrices5.zip weights5
  | _ => []

theorem inputRows_ok (hk : k ≠ 0) (hh : k ≤ 5) :
    ∀ x ∈ inputRows k, GoodMatrix k x.1 := by
  have hn : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> intro x h
  · exact matrices_good1 _ (List.of_mem_zip h).1
  · exact matrices_good2 _ (List.of_mem_zip h).1
  · exact matrices_good3 _ (List.of_mem_zip h).1
  · exact matrices_good4 _ (List.of_mem_zip h).1
  · exact matrices_good5 _ (List.of_mem_zip h).1

theorem inputRows_eq (hk : k ≠ 0) (hh : k ≤ 5) :
    smallReps k = (inputRows k).map (fun p => (decode k p.1,p.2)) := by
  have hn : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl

def evalTotal (m k : ℕ) (fs us ws : List ℕ) : ℕ :=
  if k = 0 then 2^(m - boundedRank m ws) else
  ((inputRows k).map fun p => p.2 * evalWeight m k fs us ws p.1).sum / frames k k

theorem vectors_rank (C : V ≃ₗ[F] Vec m) (ws : List ℕ) :
    boundedRank m ws = Module.finrank F (Submodule.span F (vectors C ws)) := by
  have hv : values m ws = C.toLinearMap '' (vectors C ws) := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨C.symm (unpack m x),⟨x,hx,C.apply_symm_apply _⟩,C.apply_symm_apply _⟩
    · rintro ⟨a,⟨x,hx,he⟩,rfl⟩
      exact ⟨x,hx,he.symm⟩
  let S := Submodule.span F (vectors C ws)
  have he : S.map C.toLinearMap = LinearMap.range (C.toLinearMap.comp S.subtype) := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hi : Function.Injective (C.toLinearMap.comp S.subtype) := C.injective.comp Subtype.val_injective
  rw [boundedRank_eq,hv,← Submodule.map_span,he,LinearMap.finrank_range_of_inj hi]

theorem evalTotal_eq [Module.Finite F V] (C : V ≃ₗ[F] Vec m) (f : V →ₗ[F] V)
    (hf : Represents C f fs) (hu : ∀ a ∈ us, a < 2^m) (hw : ∀ a ∈ ws, a < 2^m)
    (I N : Submodule F V) (hI : I = Submodule.span F (vectors C us))
    (hN : N = Submodule.span F (vectors C ws)) (hi : Stable f I) (h : I ≤ N)
    (hk : k ≤ 5) :
    evalTotal m k fs us ws = total f I hi N.dualAnnihilator k := by
  unfold evalTotal total
  split
  next =>
    have hv := C.finrank_eq.trans (finrank_vec_frames m)
    have hn := Subspace.finrank_add_finrank_dualAnnihilator_eq N
    rw [vectors_rank C,← hN,← hv,← hn,Nat.add_sub_cancel_left]
  next hz =>
    rw [whole,inputRows_eq hz hk,List.map_map]
    congr 2
    exact List.map_congr_left fun p hp =>
      congrArg (p.2 * ·) (evalWeight_eq C f _ hf (decode_encodes (inputRows_ok hz hk p hp))
        hu hw I N hI hN hi h)

end Gruppen2048.Binary.Third.Pairing
