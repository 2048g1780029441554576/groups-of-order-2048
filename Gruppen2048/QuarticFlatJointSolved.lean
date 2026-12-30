module

public import Gruppen2048.QuarticFlatJointWordBasis

/-! Rank and membership tests certify an entire fixed space. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence Module

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {m : ℕ} {A : V ≃ₗ[F] Vec m} {bs fs : List ℕ} {T : V →ₗ[F] V}

def solved (m : ℕ) (fs bs : List ℕ) :=
  (bs.all fun x => decide (x < 2^m) && applyBits fs x == x) &&
    boundedRank m bs == bs.length && boundedRank m (deltaWords m fs) + bs.length == m

abbrev Eigenspace (T : V →ₗ[F] V) := LinearMap.ker (T - LinearMap.id)

theorem solved_span (h : Cols A A T fs) (hs : solved m fs bs = true) :
    Span A (Eigenspace T) bs ∧ Module.finrank F (Eigenspace T) = bs.length := by
  simp only [solved,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_iff] at hs
  have he := (T - LinearMap.id).finrank_range_add_finrank_ker
  rw [← h.delta.span.rank,A.finrank_eq,Interval.finrank_vec_frames] at he
  have hd : finrank F (Eigenspace T) = bs.length := Nat.add_left_cancel (he.trans hs.2.symm)
  refine ⟨⟨fun x hx => (hs.1.1 x hx).1,?_⟩,hd⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro u ⟨x,hx,hu⟩
    change T u - u = 0
    rw [sub_eq_zero]
    apply A.injective
    rw [h.apply hu,(hs.1.1 x hx).2,hu]
  rw [← vectors_rank,hd,hs.1.2]

theorem solved_words (h : Cols A A T fs) (hs : solved m fs bs = true) :
    (generated bs).Nodup ∧ (generated bs).length = Nat.card {u // T u = u} ∧
    ∀ x, x ∈ generated bs ↔ x < 2^m ∧ ∃ u, T u = u ∧ A u = unpack m x := by
  obtain ⟨hb,hd⟩ := solved_span h hs
  have hz := byWords_cols A rfl hb.bound
  have hr := hz.span.eq.symm.trans hb.eq
  have hm (u) : u ∈ LinearMap.range (byWords A bs.length bs) ↔ T u = u := by
    rw [hr,Eigenspace,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
  refine ⟨generated_nodup hz (hb.rank.trans hd),?_,fun x => ⟨?_,?_⟩⟩
  · have he : Nat.card (Eigenspace T) = Nat.card {u // T u = u} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun u => by
        rw [Eigenspace,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero])
    rw [← he,Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod,hd]
    simp [generated]
  · intro hx
    obtain ⟨hx,v,hv⟩ := generated_mem hz hx
    exact ⟨hx,_,(hm _).mp (LinearMap.mem_range_self _ v),hv⟩
  rintro ⟨hx,u,hu,he⟩
  obtain ⟨v,rfl⟩ := (hm u).mpr hu
  obtain ⟨i,rfl⟩ := (unpack_bijective bs.length).surjective v
  have hh := hz.apply (v := unpack bs.length i.val) (x := i.val) rfl
  exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,
    unpack_inj (applyBits_lt hb.bound _) hx (hh.symm.trans he)⟩

end Gruppen2048.Binary.Fourth.Flat.Joint
