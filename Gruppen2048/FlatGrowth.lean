module

public import Gruppen2048.FlatTail
public import Gruppen2048.PcShapeLift

/-! Ein Kern der Ordnung zwei in P₃ verlängert bei einem Einserschwanz
zwangsläufig das Profil. Schon das Quadrat eines einzigen geeigneten
Elements testet daher das Wachstum. -/

@[expose] public section

namespace Gruppen2048.Flat

open PC ThirdSingle Chain

variable {G H : Type} [Group G] [Group H] {d e h i : ℕ}

def layers (d e h : ℕ) := d :: e :: List.replicate (h+2) 1

@[simp] theorem layers_length : (layers d e h).length = h+4 := by simp [layers]

theorem layers_step : layers d e (h+1) = layers d e h ++ [1] := by
  simp only [layers, List.cons_append,show h+1+2 = h+2+1 by omega,List.replicate_succ']

theorem layer_line (hg : HasShape G (layers d e h)) (hi : 2 ≤ i) (hj : i < h+4) :
    Line G i := by
  obtain ⟨k,rfl⟩ : ∃ k, i = k+2 := ⟨i-2,by omega⟩
  rw [Line,hg,hg]
  simp only [layers,List.drop_succ_cons,List.drop_replicate]
  rw [show h+2-k = h+2-(k+1)+1 by omega,List.replicate_succ,List.sum_cons,
    add_comm 1,pow_succ]

theorem Skip.map (s : Skip G i) (π : G →* H) (hπ : Function.Surjective π) : Skip H i := by
  intro y hy
  rw [← series_map π hπ] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [← map_pow,← series_map π hπ]
  exact Subgroup.mem_map_of_mem π (s x hx)

theorem Skip.pull (s : Skip H i) (π : G →* H) (hπ : Function.Surjective π)
    (hk : π.ker ≤ series G (i+2)) : Skip G i := by
  intro x hx
  have hh := s (π x) (by rw [← series_map π hπ]; exact Subgroup.mem_map_of_mem π hx)
  rw [← map_pow,← series_map π hπ,← Subgroup.mem_comap,Subgroup.comap_map_eq,
    sup_eq_left.mpr hk] at hh
  exact hh

variable [Finite G]

private theorem upper (hi : 3 ≤ i) (hl : ∀ j, 2 ≤ j → j < i → Line G j) :
    Nat.card (series G i) ≤ Nat.card (series G (i+1)) * 2 := by
  let N := series G (i+1)
  have he := (series_quotient_eq_bot_iff N (i+1)).mpr le_rfl
  have hq (j : ℕ) (h2 : 2 ≤ j) (hj : j < i) : Line (G ⧸ N) j :=
    quotient_index (i := j) (hl j h2 hj) (series_antitone (Nat.succ_le_succ hj.le))
  have hs : Nat.card (series (G ⧸ N) i) ≤ 2 := by
    rcases eq_or_lt_of_le hi with rfl|hi
    · exact third_card he (hq 2 le_rfl (by decide))
    obtain ⟨k,rfl⟩ : ∃ k, i = k+2 := ⟨i-2,by omega⟩
    exact next_bound (by omega : 2 ≤ k) he (hq 2 le_rfl (by omega))
      (hq k (by omega) (by omega)) (hq (k+1) (by omega) (by omega))
  rw [← series_quotient_card_mul (N := N) (series_antitone (Nat.le_succ i)),mul_comm]
  exact Nat.mul_le_mul_left _ hs

/-- Der Kern kann keine der schon vorhandenen eindimensionalen Schichten
verbreitern. Die Aussage verwendet nur die Größen der Schichten. -/
theorem kernel_deep {N : Subgroup G} [N.Normal] (hk : N ≤ series G 3)
    (hq : HasShape (G ⧸ N) (layers d e h)) :
    N ≤ series G (h+4) := by
  have he (j : ℕ) (h2 : 2 ≤ j) (hj : j < h+4) (hle : N ≤ series G (j+1)) : Line G j := by
    rw [Line,← series_quotient_card_mul (hle.trans (series_antitone (Nat.le_succ j))),
      ← series_quotient_card_mul hle,Nat.mul_right_comm]
    exact congrArg (· * Nat.card N) (show Nat.card (series (G ⧸ N) j) = _
      from layer_line hq h2 hj)
  suffices ∀ i, 3 ≤ i → i ≤ h+4 → N ≤ series G i from this _ (by omega) le_rfl
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => hk
  | succ i hi ih =>
    intro hlt
    have hn := ih (by omega)
    have hu := upper hi (fun j hj hj' => he j hj (by omega)
      (hn.trans (series_antitone (by omega))))
    let K := series G (i+1) ⊔ N
    have hh : Nat.card (series (G ⧸ N) (i+1)) * Nat.card N = Nat.card K := by
      have hle : N ≤ K := le_sup_right
      have hm : K.map (QuotientGroup.mk' N) = series (G ⧸ N) (i+1) := by
        rw [show K = series G (i+1) ⊔ N from rfl,Subgroup.map_sup,
          series_map _ (QuotientGroup.mk'_surjective N),(Subgroup.map_eq_bot_iff _).mpr
            (by rw [QuotientGroup.ker_mk']),sup_bot_eq]
      let f := (QuotientGroup.mk' N).comp K.subtype
      have hf : f.ker = N.subgroupOf K := by
        ext u
        exact QuotientGroup.eq_one_iff _
      have hr : f.range = K.map (QuotientGroup.mk' N) := by
        rw [MonoidHom.range_comp,Subgroup.range_subtype]
      have hc := Subgroup.card_ker_mul_card_range f
      rw [hf,hr,hm,Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,mul_comm] at hc
      exact hc
    have hc := series_quotient_card_mul hn
    rw [show Nat.card (series (G ⧸ N) i) = Nat.card (series (G ⧸ N) (i+1)) * 2 from
      layer_line hq (by omega) (by omega),Nat.mul_right_comm,hh] at hc
    have heq : series G (i+1) = K :=
      Subgroup.eq_of_le_of_card_ge le_sup_left (by omega)
    exact heq.symm ▸ (show N ≤ K from le_sup_right)

end Gruppen2048.Flat
