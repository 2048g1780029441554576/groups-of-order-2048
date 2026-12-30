module

public import Gruppen2048.ThirdSingle

/-!
# Die dritte und vierte Schicht bei elementarabelschem P₂

Hat P₂/P₃ Ordnung zwei und enthält P₂ nur Elemente vom Quadrat eins,
so ist schon P₄ trivial. Zuerst wird in G/P₄ eine Achse y gefunden, für
die [−,y] auf P₂/P₃ nichttrivial ist und [y²,x] die dritte Schicht erzeugt.
Dann zeigen wir modulo P₅, dass alle Elemente P₃ zentralisieren.
-/

@[expose] public section

namespace Gruppen2048.ThirdSingle

open scoped commutatorElement
open LastPair

variable {G : Type} [Group G] {i j : ℕ}

theorem mem_map_iff {N : Subgroup G} [N.Normal] (hle : N ≤ series G i) (x : G) :
    QuotientGroup.mk' N x ∈ series (G ⧸ N) i ↔ x ∈ series G i := by
  rw [← series_map (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N),
    ← Subgroup.mem_comap, Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hle]

theorem square_bracket (y z : G) : ⁅y ^ 2,z⁆ ∈ series G 2 :=
  bracket_mem (i := 1) ⟨_,pow_mem_series y 1⟩ z

private theorem right_twice {u z : G} (h : ⁅u,z⁆ ^ 2 = 1) :
    ⁅u,z ^ 2⁆ = ⁅⁅u,z⁆,z⁆ := by
  have hh : ⁅u,z⁆⁻¹ = ⁅u,z⁆ := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, h])
  rw [sq z, commutatorElement_mul_right_eq_mul_conj, commutatorElement_def ⁅u,z⁆ z, hh]

private theorem left_twice {u z : G} (h : ⁅u,z⁆ ^ 2 = 1) :
    ⁅u ^ 2,z⁆ = ⁅u,⁅u,z⁆⁆ := by
  have hh : ⁅u,z⁆⁻¹ = ⁅u,z⁆ := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, h])
  rw [sq u, commutatorElement_mul_left_eq_conj_mul, commutatorElement_def u ⁅u,z⁆, hh]

variable [Finite G]

theorem quotient_index {N : Subgroup G} [N.Normal]
    (he : Nat.card (series G i) = Nat.card (series G (i+1)) * 2)
    (hN : N ≤ series G (i+1)) :
    Nat.card (series (G ⧸ N) i) = Nat.card (series (G ⧸ N) (i+1)) * 2 := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := N))
  rw [series_quotient_card_mul (hN.trans (series_antitone (Nat.le_succ i))),
    Nat.mul_right_comm, series_quotient_card_mul hN, he]

omit [Finite G] in
theorem quotient_exp {N : Subgroup G} [N.Normal]
    (hs : ∀ u : series G i, (u : G) ^ 2 ∈ N) :
    ∀ v : series (G ⧸ N) i, v.val ^ 2 = 1 := by
  rintro ⟨v,hv⟩
  rw [← series_map (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)] at hv
  obtain ⟨x,hx,rfl⟩ := hv
  change QuotientGroup.mk' N x ^ 2 = 1
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (hs ⟨x,hx⟩)

private theorem axis (hend : series G 4 = ⊥)
    (he : Nat.card (series G 2) = Nat.card (series G 3) * 2)
    (hs : ∀ u : series G 2, (u : G) ^ 2 = 1) (hn : series G 3 ≠ ⊥) :
    ∃ y x : G, ⁅y ^ 2,x⁆ ∉ series G 3 ∧
      ∀ t : series G 2, (t : G) ∉ series G 3 → ⁅(t : G),y⁆ ≠ 1 := by
  have hle : series G 3 ≤ series G 2 := series_antitone (by decide : 2 ≤ 3)
  have noncentral : ¬ ∀ (u : series G 2) (z : G), ⁅u.val,z⁆ = 1 := by
    intro h
    exact hn (eq_bot_iff.mpr ((generated (i := 2) ⊥).mpr ⟨hs,h⟩))
  have aux (v : series G 2) (hv : (v : G) ∉ series G 3) :
      ∃ z : G, ⁅v.val,z⁆ ≠ 1 := by
    by_contra! h
    exact noncentral fun u z => span hle he (bracketLeft (i := 2) hend z)
      (bracket_trivial hend z) v hv (N := ⊥) (h z) u
  have hsq (u : series G 1) : u.val ^ 2 ∈ series G 3 := by
    by_contra h
    obtain ⟨z,hz⟩ := aux ⟨_,square_mem u⟩ h
    exact hz ((bracket_square (i := 1) hend le_rfl u z).trans (hs ⟨_,bracket_mem u z⟩))
  obtain ⟨y,x,hx⟩ := find_bracket he hsq
  obtain ⟨z,hz⟩ := aux ⟨_,square_bracket y x⟩ hx
  have hex : ∃ w : G, ⁅y ^ 2,w ^ 2⁆ ≠ 1 := by
    by_contra! h
    have hc := ((series_succ_eq_bot_iff 3).mp hend).2
    have h' (w : G) (hw : ⁅y ^ 2,w⁆ ∉ series G 3) : ⁅⁅y ^ 2,x⁆,w⁆ = 1 :=
      span hle he (bracketLeft (i := 2) hend w) (bracket_trivial hend w)
        ⟨_,square_bracket y w⟩ hw (N := ⊥) ((bracket_twice hs y w).symm.trans (h w))
          ⟨_,square_bracket y x⟩
    by_cases hw : ⁅y ^ 2,z⁆ ∈ series G 3
    · have hxz : ⁅y ^ 2,x*z⁆ ∉ series G 3 := by
        rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ x,
          Subgroup.mem_center_iff.mp (hc hw) x, ← mul_assoc, mul_inv_cancel_right,
          (series G 3).mul_mem_cancel_right hw]
        exact hx
      let f := bracketRight (i := 2) hend ⟨_,square_bracket y x⟩
      have hh : f (x*z) = 1 := h' _ hxz
      rw [map_mul, show f x = 1 from h' x hx, one_mul] at hh
      exact hz hh
    · exact hz (h' z hw)
  obtain ⟨w,hw⟩ := hex
  refine ⟨y,x,hx,?_⟩
  intro t ht hty
  have hh : ⁅⁅w ^ 2,y⁆,y⁆ = 1 :=
    span hle he (bracketLeft (i := 2) hend y) (bracket_trivial hend y)
      t ht (N := ⊥) hty ⟨_,square_bracket w y⟩
  rw [← bracket_twice hs, ← commutatorElement_inv, inv_eq_one] at hh
  exact hw hh

private theorem axis_lift (he : Nat.card (series G 2) = Nat.card (series G 3) * 2)
    (hs : ∀ u : series G 2, (u : G) ^ 2 = 1) (hn : ¬ series G 3 ≤ series G 4) :
    ∃ y x : G, ⁅y ^ 2,x⁆ ∉ series G 3 ∧
      ∀ t : series G 2, (t : G) ∉ series G 3 → ⁅(t : G),y⁆ ∉ series G 4 := by
  let N := series G 4
  let q := QuotientGroup.mk' N
  have he' := quotient_index (i := 2) (N := N) he (series_antitone (by decide : 3 ≤ 4))
  have hs' := quotient_exp (i := 2) (N := N) (fun u => by rw [hs u]; exact N.one_mem)
  have hn' := mt (series_quotient_eq_bot_iff N 3).mp hn
  obtain ⟨y,x,hx,hy⟩ := axis ((series_quotient_eq_bot_iff N 4).mpr le_rfl) he' hs' hn'
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N x
  have hm := mem_map_iff (G := G) (N := N) (i := 3) (series_antitone (by decide : 3 ≤ 4))
  rw [← map_pow, ← map_commutatorElement, hm] at hx
  refine ⟨y,x,hx,?_⟩
  intro t ht h
  have hh : q t.val ∈ series (G ⧸ N) 2 :=
    (mem_map_iff (series_antitone (by decide : 2 ≤ 4)) _).mpr t.property
  apply hy ⟨_,hh⟩ (mt (hm _).mp ht)
  change ⁅q t.val, q y⁆ = 1
  rw [← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr h


/-- Ob ein Kommutator mit w die vierte Schicht trifft, ist unabhängig
von der Wahl des Erzeugers der dritten Schicht. -/
private theorem swap_axis (he : Nat.card (series G 2) = Nat.card (series G 3) * 2)
    (t u : series G 2) (hu : u.val ∉ series G 3)
    (w : G) (ht : ⁅t.val,w⁆ ∉ series G 4) : ⁅u.val,w⁆ ∉ series G 4 := by
  let N := series G 4
  let q := QuotientGroup.mk' N
  have he' := quotient_index (i := 2) (N := N) he (series_antitone (by decide : 3 ≤ 4))
  have hend := (series_quotient_eq_bot_iff N 4).mpr le_rfl
  have hm := mem_map_iff (G := G) (N := N) (i := 2) (series_antitone (by decide : 2 ≤ 4))
  let v : series (G ⧸ N) 2 := ⟨q u.val, (hm _).mpr u.property⟩
  have hv : v.val ∉ series (G ⧸ N) 3 :=
    mt (mem_map_iff (series_antitone (by decide : 3 ≤ 4)) _).mp hu
  intro h
  have hw : ⁅v.val,q w⁆ = 1 := by
    change ⁅q u.val,q w⁆ = 1
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr h
  have hh : ⁅q t.val, q w⁆ = 1 :=
    span (series_antitone (by decide : 2 ≤ 3)) he' (bracketLeft (i := 2) hend (q w))
      (bracket_trivial hend (q w)) v hv (N := ⊥) hw ⟨_,(hm _).mpr t.property⟩
  rw [← map_commutatorElement] at hh
  exact ht ((QuotientGroup.eq_one_iff _).mp hh)

private theorem fourth_index (he : Nat.card (series G 2) = Nat.card (series G 3) * 2)
    (hn : ¬ series G 3 ≤ series G 4) :
    Nat.card (series G 3) = Nat.card (series G 4) * 2 := by
  let N := series G 4
  have he' := quotient_index (i := 2) (N := N) he (series_antitone (by decide : 3 ≤ 4))
  have hh := third_card ((series_quotient_eq_bot_iff N 4).mpr le_rfl) he'
  have hn' := mt (series_quotient_eq_bot_iff N 3).mp hn
  have hc := Subgroup.card_lt_of_lt (bot_lt_iff_ne_bot.mpr hn')
  rw [Subgroup.card_bot] at hc
  rw [← series_quotient_card_mul (G := G) (N := N) (series_antitone (by decide : 3 ≤ 4)),
    show Nat.card (series (G ⧸ N) 3) = 2 by omega, Nat.mul_comm]

private theorem central_axis (hend : series G 5 = ⊥)
    (he : Nat.card (series G 2) = Nat.card (series G 3) * 2)
    (hf : Nat.card (series G 3) = Nat.card (series G 4) * 2)
    (hs : ∀ u : series G 2, (u : G) ^ 2 = 1)
    (w z : G) (hw : ⁅⁅w ^ 2,z⁆,w⁆ ∉ series G 4) :
    ∀ v : series G 3, ⁅v.val,w⁆ = 1 := by
  let t : series G 2 := ⟨_,square_bracket w z⟩
  have h4 : (w ^ 2) ^ 2 ∈ series G 3 := by
    by_contra hn
    have hh := swap_axis he t ⟨_,square_mem (i := 1) ⟨_,pow_mem_series w 1⟩⟩ hn w hw
    exact hh (by
      change ⁅(w ^ 2) ^ 2,w⁆ ∈ series G 4
      rw [(((Commute.refl w).pow_left 2).pow_left 2).commutator_eq]
      exact (series G 4).one_mem)
  have gen (v : series G 3) (hv : v.val ∉ series G 4) (hc : ⁅v.val,w⁆ = 1) :
      ∀ a : series G 3, ⁅a.val,w⁆ = 1 :=
    span (series_antitone (by decide : 3 ≤ 4)) hf (bracketLeft (i := 3) hend w)
      (bracket_trivial hend w) v hv (N := ⊥) hc
  by_cases hk : (w ^ 2) ^ 2 ∈ series G 4
  · have hc : ⁅(w ^ 2) ^ 2,z⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp (((series_succ_eq_bot_iff 4).mp hend).2 hk) z).symm
    rw [left_twice (hs t), ← commutatorElement_inv, inv_eq_one] at hc
    have hsq := hs ⟨_,series_antitone (by decide : 2 ≤ 3) (bracket_mem t w)⟩
    exact gen ⟨_,bracket_mem t w⟩ hw ((right_twice hsq).symm.trans hc)
  · exact gen ⟨_,h4⟩ hk ((((Commute.refl w).pow_left 2).pow_left 2).commutator_eq)

omit [Finite G] in
private theorem mul_out {N : Subgroup G} [N.Normal] {u x z : G}
    (hx : ⁅u,x⁆ ∉ N) (hz : ⁅u,z⁆ ∈ N) : ⁅u,x*z⁆ ∉ N := by
  let q := QuotientGroup.mk' N
  have h : ⁅q u,q z⁆ = 1 := by
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr hz
  intro k
  have j : q ⁅u,x*z⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr k
  rw [map_commutatorElement, map_mul, commutatorElement_mul_right_eq_mul_conj,
    h, mul_one, mul_inv_cancel_right, ← map_commutatorElement] at j
  exact hx ((QuotientGroup.eq_one_iff _).mp j)

omit [Finite G] in
private theorem out_mul {N : Subgroup G} [N.Normal] {u x z : G}
    (hx : ⁅u,x⁆ ∉ N) (hz : ⁅u,z⁆ ∈ N) : ⁅u,z*x⁆ ∉ N := by
  let q := QuotientGroup.mk' N
  have h : ⁅q u,q z⁆ = 1 := by
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr hz
  intro k
  have j : q ⁅u,z*x⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr k
  rw [map_commutatorElement, map_mul, commutatorElement_mul_right_eq_mul_conj,
    h, one_mul, mul_inv_eq_one, mul_eq_left, ← map_commutatorElement] at j
  exact hx ((QuotientGroup.eq_one_iff _).mp j)

/-- Bei P₅ = 1 und elementarabelschem P₂ ist schon P₄ trivial. -/
theorem elementary_fourth (hend : series G 5 = ⊥)
    (he : Nat.card (series G 2) = Nat.card (series G 3) * 2)
    (hs : ∀ u : series G 2, (u : G) ^ 2 = 1) : series G 4 = ⊥ := by
  by_cases hn : series G 3 ≤ series G 4
  · have h := le_antisymm hn (series_antitone (by decide : 3 ≤ 4))
    rw [show series G 4 = series G 5 by
      conv => lhs; rw [series_succ 3, h, ← series_succ]
      , hend]
  have hf := fourth_index he hn
  obtain ⟨y,x,hx,hy⟩ := axis_lift he hs hn
  have cy := central_axis hend he hf hs y x (hy ⟨_,square_bracket y x⟩ hx)
  have active (w : G) (hw : ⁅⁅y ^ 2,w⁆,w⁆ ∉ series G 4) :
      ∀ v : series G 3, ⁅v.val,w⁆ = 1 := by
    have h : ⁅w ^ 2,y⁆ ∉ series G 3 := by
      intro h'
      have hh := bracket_mem (i := 3) ⟨_,h'⟩ y
      apply hw
      rw [← bracket_twice hs, ← commutatorElement_inv, bracket_twice hs]
      exact (series G 4).inv_mem hh
    exact central_axis hend he hf hs w y (swap_axis he
      ⟨_,square_bracket y w⟩ ⟨_,square_bracket w y⟩ h w hw)
  have good (w : G) (hw : ⁅y ^ 2,w⁆ ∉ series G 3) (v : series G 3) :
      ⁅v.val,w⁆ = 1 := by
    by_cases h : ⁅⁅y ^ 2,w⁆,w⁆ ∈ series G 4
    · have hwy : ⁅⁅y ^ 2,w*y⁆,w*y⁆ ∉ series G 4 := by
        rw [commutatorElement_mul_right_eq_mul_conj (y ^ 2), ((Commute.refl y).pow_left 2).commutator_eq,
          mul_one, mul_inv_cancel_right]
        exact out_mul (hy ⟨_,square_bracket y w⟩ hw) h
      have j : bracketRight hend v (w*y) = 1 := active _ hwy v
      rw [map_mul, show bracketRight hend v y = 1 from cy v, mul_one] at j
      exact j
    · exact active _ h v
  apply eq_bot_iff.mpr
  apply (generated (i := 3) _).mpr
  refine ⟨fun v => hs ⟨_,series_antitone (by decide : 2 ≤ 3) v.property⟩, ?_⟩
  intro v z
  by_cases hz : ⁅y ^ 2,z⁆ ∈ series G 3
  · have j : bracketRight hend v (x*z) = 1 := good _ (mul_out hx hz) v
    rw [map_mul, show bracketRight hend v x = 1 from good _ hx v, one_mul] at j
    exact j
  · exact good z hz v

end Gruppen2048.ThirdSingle
