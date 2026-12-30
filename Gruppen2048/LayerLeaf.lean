module

public import Gruppen2048.LayerEval
public import Gruppen2048.LayerFubini

/-! Interpretation der binären Restspalten als lineares System mit
beliebig vielen Nullspalten. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Eval

open Third

def col (m : ℕ) (xs : List ℕ) (i : ℕ) := unpack m (xs[i]?.getD 0)

def matrix (m n : ℕ) (xs : List ℕ) : Vec n →ₗ[F] Vec m where
  toFun x := ∑ i, x i • col m xs i.val
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

theorem col_at (m : ℕ) (xs : List ℕ) (i : Fin xs.length) :
    col m xs i.val = unpack m xs[i.val] := by simp [col,i.isLt]

def span (m : ℕ) (xs : List ℕ) := Submodule.span F {v | v ∈ xs.map (unpack m)}

theorem matrix_range (m : ℕ) (xs : List ℕ) :
    LinearMap.range (matrix m xs.length xs) = span m xs := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change (∑ i, x i • col m xs i.val) ∈ span m xs
    refine Submodule.sum_mem (span m xs) fun i _ => (span m xs).smul_mem _ ?_
    rw [col_at]
    exact Submodule.subset_span (List.mem_map_of_mem (List.getElem_mem (l := xs) i.isLt))
  · rw [span,Submodule.span_le]
    intro v hv
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
    refine ⟨Pi.single (⟨i,hi⟩ : Fin xs.length) 1,?_⟩
    change ∑ j : Fin xs.length, ((Pi.single (⟨i,hi⟩ : Fin xs.length) 1 : Vec xs.length) j) •
      col m xs j.val = _
    rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin xs.length)]
    · rw [Pi.single_eq_same,one_smul,col_at]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,zero_smul]
    · simp

theorem aug_rank (m b : ℕ) (xs : List ℕ) (h : ∀ x ∈ b::xs, x < 2^m) :
    bitRank (b::xs) = bitRank xs ↔ unpack m b ∈ span m xs := by
  have he : span m (b::xs) = Submodule.span F {unpack m b} ⊔ span m xs := by
    have hs : {v | v ∈ (b::xs).map (unpack m)} =
        insert (unpack m b) {v | v ∈ xs.map (unpack m)} := by ext v; simp
    rw [span,hs,Submodule.span_insert]
    rfl
  rw [bitRank_eq m _ h,bitRank_eq m xs (fun x hx => h _ (List.mem_cons_of_mem _ hx))]
  change Module.finrank F (span m (b::xs)) = Module.finrank F (span m xs) ↔ _
  rw [he,← Submodule.span_singleton_le_iff_mem]
  constructor
  · intro hn
    have heq := Submodule.eq_of_le_of_finrank_eq le_sup_right hn.symm
    exact sup_eq_right.mp heq.symm
  · intro hle
    rw [sup_eq_right.mpr hle]

theorem leaf_eq (m b : ℕ) (xs : List ℕ) (h : bounded m (b::xs) = true) :
    leaf b xs = Nat.card {x : Vec xs.length // matrix m xs.length xs x = unpack m b} := by
  have hb : ∀ x ∈ b::xs, x < 2^m := by simpa [bounded,List.all_eq_true] using h
  rw [← linear_solutions,solutions,Module.finrank_fin_fun,matrix_range]
  have hr : bitRank xs = Module.finrank F (span m xs) :=
    bitRank_eq m xs (fun x hx => hb _ (List.mem_cons_of_mem _ hx))
  split
  next hmem =>
    have he := (aug_rank _ _ _ hb).mpr hmem
    simp [leaf,he,hr]
  next hmem =>
    have he := mt (aug_rank _ _ _ hb).mp hmem
    have hne : Nat.beq (bitRank (b::xs)) (bitRank xs) = false := by
      change (bitRank (b::xs) == bitRank xs) = false
      simp [he]
    rw [leaf]
    dsimp only
    rw [hne]

#print axioms leaf_eq

end Gruppen2048.Binary.Fourth.Layer.Eval
