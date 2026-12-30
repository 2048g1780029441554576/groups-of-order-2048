module

public import Gruppen2048.ThirdSingleTail
public import Gruppen2048.SmallSecond

/-!
# Auf zwei zweidimensionale Schichten folgt höchstens Dimension zwei

Sei P₄ trivial und A die von P₃ und den Quadraten in P₁ erzeugte Gruppe.
Bei zweidimensionaler zweiter Schicht hat A in P₂ höchstens Index zwei.
Wenn A = P₂ gilt, erzeugen die Quadrate von P₂ das ganze letzte Glied.
Andernfalls liefert ein Kommutator [y²,x] außerhalb A eine Richtung. Die
Quadrate in P₂ liefern dann höchstens eine weitere Richtung.
-/

@[expose] public section

namespace Gruppen2048.DoubleTwo

open scoped commutatorElement
open LastPair ThirdSingle

variable {G : Type} [Group G]

abbrev A (G : Type) [Group G] := squares G 1 ⊔ series G 3

theorem A_sub (G : Type) [Group G] : A G ≤ series G 2 :=
  sup_le (squares_sub G 1) (series_antitone (by decide : 2 ≤ 3))

theorem square_in_A (u : series G 1) : u.val ^ 2 ∈ A G := Subgroup.mem_sup_left (mem_squares u)

abbrev S (hend : series G 4 = ⊥) := (squareHom (i := 2) hend (by decide)).range

theorem S_sub (hend : series G 4 = ⊥) : S hend ≤ series G 3 := by
  rintro _ ⟨u,rfl⟩
  exact square_mem u

theorem S_central (hend : series G 4 = ⊥) : S hend ≤ Subgroup.center G :=
  (S_sub hend).trans ((series_succ_eq_bot_iff 3).mp hend).2

theorem bracket_A (hend : series G 4 = ⊥) (u : series G 2) (hu : u.val ∈ A G) (x : G) :
    ⁅u.val,x⁆ ∈ S hend := by
  let f := bracketLeft (i := 2) hend x
  let M := ((S hend).comap f).map (series G 2).subtype
  have hle : A G ≤ M := by
    apply sup_le
    · apply squares_le
      intro v
      refine ⟨⟨_,square_mem v⟩, ?_, rfl⟩
      change ⁅v.val ^ 2,x⁆ ∈ S hend
      rw [bracket_square (i := 1) hend le_rfl v]
      exact ⟨⟨_,bracket_mem v x⟩,rfl⟩
    · intro v hv
      let w : series G 2 := ⟨v,series_antitone (by decide : 2 ≤ 3) hv⟩
      refine ⟨w, ?_,rfl⟩
      change f w ∈ S hend
      rw [show f w = 1 from bracket_trivial hend x w hv]
      exact (S hend).one_mem
  obtain ⟨v,hv,he⟩ := hle hu
  have h : v = u := Subtype.ext he
  subst v
  exact hv

/-- Abgesehen von den Quadraten ist ein Kommutator mit der zweiten
Potenz dasselbe wie der iterierte Kommutator. -/
theorem square_right (hend : series G 4 = ⊥) (u : series G 1) (z : G) :
    ⁅u.val,z ^ 2⁆ = ⁅⁅u.val,z⁆,z⁆ * ⁅u.val,z⁆ ^ 2 := by
  let c := ⁅u.val,z⁆
  have hc : c ^ 2 ∈ Subgroup.center G :=
    S_central hend (show c ^ 2 ∈ S hend from ⟨⟨_,bracket_mem u z⟩,rfl⟩)
  rw [sq z, commutatorElement_mul_right_eq_mul_conj, commutatorElement_def ⁅u.val,z⁆ z]
  change c * z * c * z⁻¹ = c * z * c⁻¹ * z⁻¹ * c ^ 2
  rw [mul_assoc _ z⁻¹, Subgroup.mem_center_iff.mp hc z⁻¹, ← mul_assoc, mul_assoc (c*z) (c⁻¹), sq,
    inv_mul_cancel_left]

theorem bracket_out (h : ¬series G 2 ≤ A G) : ∃ y x : G, ⁅y ^ 2,x⁆ ∉ A G := by
  by_contra! hh
  let N := A G
  let q := QuotientGroup.mk' N
  apply h
  apply (series_quotient_eq_bot_iff N 2).mp
  apply (series_succ_eq_bot_iff 1).mpr
  refine ⟨fun v hv => quotient_exp (i := 1) (N := N) square_in_A ⟨v,hv⟩, ?_⟩
  rw [series_one_eq (G := G ⧸ N)]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨v,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro w
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N v
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N w
  symm
  rw [← commutatorElement_eq_one_iff_mul_comm, ← map_pow, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (hh x y)

variable [Finite G]

theorem strict_double {U V : Subgroup G} (hu : U < V) :
    Nat.card U * 2 ≤ Nat.card V := by
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hu.le
  have hc := Subgroup.card_lt_of_lt hu
  have hk2 : 2 ≤ k := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (Nat.card U) (by omega : k ≤ 1)
    rw [← hk, mul_one] at hh
    omega
  rw [hk]
  exact Nat.mul_le_mul_left _ hk2

theorem join_bound (U V : Subgroup G) [V.Normal] :
    Nat.card ↥(U ⊔ V) ≤ Nat.card U * Nat.card V := by
  let f : U × V → ↥(U ⊔ V) := fun p =>
    ⟨p.1.val * p.2.val, Subgroup.mem_sup_of_normal_right.mpr
      ⟨_, p.1.property, _, p.2.property, rfl⟩⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_surjective f
  intro u
  obtain ⟨x,hx,y,hy,he⟩ := Subgroup.mem_sup_of_normal_right.mp u.property
  exact ⟨(⟨x,hx⟩,⟨y,hy⟩), Subtype.ext he⟩

/-- Beim dritten Eintrag zwei und A echt kann das Quadratbild von P₂
nicht zweidimensional sein. Sonst ergäben sich drei echte Inklusionen
zwischen P₃ und P₂. -/
theorem square_small (hend : series G 4 = ⊥)
    (h2 : Nat.card (series G 2) = Nat.card (series G 3) * 4)
    (y x : G) (hx : ⁅y ^ 2,x⁆ ∉ A G) : Nat.card (S hend) ≤ 2 := by
  by_contra! hn
  let f := squareHom (i := 2) hend (by decide)
  let K := (series G 3).subgroupOf (series G 2)
  have he : f.ker ≤ K := by
    by_contra h
    have hlt : K < f.ker :=
      lt_of_le_not_ge (fun u hu => square_trivial hend (by decide : 1 ≤ 2) u hu) h
    have hd := strict_double hlt
    have hk : Nat.card K = Nat.card (series G 3) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (series_antitone (G := G)
        (by decide : 2 ≤ 3))).toEquiv
    have hc := Subgroup.card_ker_mul_card_range f
    have hi := Nat.mul_lt_mul_of_pos_left hn (Nat.card_pos (α := f.ker))
    change Nat.card f.ker * 2 < Nat.card f.ker * Nat.card f.range at hi
    omega
  have test (u : series G 1) (z : G) (hc : Commute (u.val ^ 2) z) :
      ⁅u.val,z⁆ ∈ series G 3 :=
    he (show (⟨_,bracket_mem u z⟩ : series G 2) ∈ f.ker from
      (bracket_square (i := 1) hend le_rfl u z).symm.trans hc.commutator_eq)
  let M := A G ⊓ Subgroup.centralizer ({y} : Set G)
  have h0 : series G 3 < M := by
    refine lt_of_le_not_ge (le_inf le_sup_right
      (((series_succ_eq_bot_iff 3).mp hend).2.trans (Subgroup.center_le_centralizer _))) ?_
    intro h
    have hy : (y ^ 2) ^ 2 ∈ series G 3 := h ⟨square_in_A ⟨_,pow_mem_series y 1⟩,
      Subgroup.mem_centralizer_singleton_iff.mpr (((Commute.refl y).pow_left 2).pow_left 2)⟩
    exact hx (Subgroup.mem_sup_right (test ⟨_,pow_mem_series y 1⟩ x
      (Subgroup.mem_center_iff.mp (((series_succ_eq_bot_iff 3).mp hend).2 hy) x).symm))
  have h1 : M < A G := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    let c : series G 1 := ⟨⁅y,x⁆,Subgroup.mem_sup_right
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))⟩
    have hy := Subgroup.mem_centralizer_singleton_iff.mp (h (square_in_A c)).2
    have hb := test c y hy
    have hc : ⁅y,c.val⁆ ∈ A G := by
      rw [← commutatorElement_inv]
      exact (A G).inv_mem (Subgroup.mem_sup_right hb)
    apply hx
    rw [sq y, commutatorElement_mul_left_eq_conj_mul]
    have hm := (A G).mul_mem hc (square_in_A c)
    rw [commutatorElement_def y c.val, sq, mul_assoc _ c.val⁻¹, inv_mul_cancel_left] at hm
    exact hm
  have h3 : A G < series G 2 :=
    lt_of_le_not_ge (A_sub G) fun h => hx (h (square_bracket y x))
  have hc := strict_double h0
  have hd := strict_double h1
  have hf := strict_double h3
  have hp := Nat.card_pos (α := series G 3)
  omega


theorem A_index (h1 : Nat.card (series G 1) = Nat.card (series G 2) * 4) :
    Nat.card (series G 2) ≤ Nat.card (A G) * 2 := by
  let N := A G
  have he : series (G ⧸ N) 3 = ⊥ := (series_quotient_eq_bot_iff N _).mpr le_sup_right
  have hs := quotient_exp (i := 1) (N := N) square_in_A
  have hi : Nat.card (series (G ⧸ N) 1) = Nat.card (series (G ⧸ N) 2) * 4 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := N))
    rw [series_quotient_card_mul ((A_sub G).trans (series_antitone (by decide : 1 ≤ 2))),
      Nat.mul_right_comm, series_quotient_card_mul (A_sub G), h1]
  have hb := SmallSecond.elementary_bound he (fun v hv => hs ⟨v,hv⟩) hi
  rw [← series_quotient_card_mul (A_sub G), Nat.mul_comm (Nat.card (A G))]
  exact Nat.mul_le_mul_right _ hb

private theorem from_generator (hend : series G 4 = ⊥)
    (ha : Nat.card (series G 2) ≤ Nat.card (A G) * 2)
    {N : Subgroup G} (hn : S hend ≤ N) (t : series G 2) (ht : t.val ∉ A G)
    (x : G) (hx : ⁅t.val,x⁆ ∈ N) (u : series G 2) : ⁅u.val,x⁆ ∈ N := by
  let M := N.comap (bracketLeft (i := 2) hend x)
  let K := (A G).subgroupOf (series G 2)
  have hlt : K < M :=
    lt_of_le_not_ge (fun v hv => hn (bracket_A hend v hv x)) (fun h => ht (h hx))
  have hk : Nat.card K = Nat.card (A G) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (A_sub G)).toEquiv
  have hm := strict_double hlt
  rw [hk] at hm
  exact (Subgroup.eq_top_iff' _).mp (M.eq_top_of_le_card (ha.trans hm)) u

omit [Finite G] in
private theorem bracket_swap (hend : series G 4 = ⊥) {N : Subgroup G} (hn : S hend ≤ N)
    (y z : G) (h : ⁅⁅z ^ 2,y⁆,y⁆ ∈ N) : ⁅⁅y ^ 2,z⁆,z⁆ ∈ N := by
  have j (u v : G) : ⁅u ^ 2,v ^ 2⁆ ∈ N ↔ ⁅⁅u ^ 2,v⁆,v⁆ ∈ N := by
    have hh : ⁅u ^ 2,v⁆ ^ 2 ∈ N := hn (show ⁅u ^ 2,v⁆ ^ 2 ∈ S hend from
      ⟨⟨_,square_bracket u v⟩,rfl⟩)
    have he := square_right hend ⟨u ^ 2,pow_mem_series u 1⟩ v
    change ⁅u ^ 2,v ^ 2⁆ = ⁅⁅u ^ 2,v⁆,v⁆ * ⁅u ^ 2,v⁆ ^ 2 at he
    rw [he, N.mul_mem_cancel_right hh]
  apply (j y z).mp
  rw [← commutatorElement_inv]
  exact N.inv_mem ((j z y).mpr h)

/-- Neben dem Quadratbild genügt bei Index zwei der Beitrag genau eines
iterierten Kommutators. -/
theorem one_more (hend : series G 4 = ⊥)
    (ha : Nat.card (series G 2) ≤ Nat.card (A G) * 2)
    (y x : G) (hx : ⁅y ^ 2,x⁆ ∉ A G) :
    Nat.card (series G 3) ≤ Nat.card (S hend) * 2 := by
  let t : series G 2 := ⟨_,square_bracket y x⟩
  let B := Subgroup.zpowers ⁅t.val,y⁆
  have hb : B ≤ series G 3 := Subgroup.zpowers_le.mpr (bracket_mem t y)
  let : B.Normal := Subgroup.normal_of_le_center
    (hb.trans ((series_succ_eq_bot_iff 3).mp hend).2)
  let N := S hend ⊔ B
  have hn : S hend ≤ N := le_sup_left
  have hc : Nat.card N ≤ Nat.card (S hend) * 2 := by
    refine (join_bound _ _).trans (Nat.mul_le_mul_left _ ?_)
    rw [Nat.card_zpowers]
    exact orderOf_le_of_pow_eq_one (by decide : 0 < 2)
      (((series_succ_eq_bot_iff 3).mp hend).1 _ (bracket_mem t y))
  have hy : ∀ u : series G 2, ⁅u.val,y⁆ ∈ N :=
    from_generator hend ha hn t hx y (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  have good (z : G) (hz : ⁅y ^ 2,z⁆ ∉ A G) (u : series G 2) : ⁅u.val,z⁆ ∈ N :=
    from_generator hend ha hn ⟨_,square_bracket y z⟩ hz z
      (bracket_swap hend hn y z (hy ⟨_,square_bracket z y⟩)) u
  refine (Subgroup.card_le_of_le ((generated (i := 2) N).mpr
    ⟨fun u => hn (show u.val ^ 2 ∈ S hend from ⟨u,rfl⟩),?_⟩)).trans hc
  intro u z
  by_cases hz : ⁅y ^ 2,z⁆ ∈ A G
  · have hxz : ⁅y ^ 2,x*z⁆ ∉ A G := by
      have hh := Subgroup.Normal.conj_mem _ hz x
      rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ x, mul_assoc ⁅y ^ 2,x⁆,
        (A G).mul_mem_cancel_right hh]
      exact hx
    have hh : bracketRight hend u (x*z) ∈ N := good (x*z) hxz u
    rw [map_mul, N.mul_mem_cancel_left (show bracketRight hend u x ∈ N from good x hx u)] at hh
    exact hh
  · exact good z hz u

theorem fourth_bound (hend : series G 4 = ⊥)
    (ha : Nat.card (series G 2) ≤ Nat.card (A G) * 2)
    (h2 : Nat.card (series G 2) = Nat.card (series G 3) * 4) :
    Nat.card (series G 3) ≤ 4 := by
  by_cases hall : series G 2 ≤ A G
  · have hb : Nat.card (S hend) ≤ 4 :=
      image_bound (series_antitone (by decide : 2 ≤ 3)) h2 _
        (square_trivial (i := 2) hend (by decide))
    exact (Subgroup.card_le_of_le ((generated (i := 2) (S hend)).mpr
      ⟨fun u => ⟨u,rfl⟩,fun u => bracket_A hend u (hall u.property)⟩)).trans hb
  obtain ⟨y,x,hx⟩ := bracket_out hall
  exact (one_more hend ha y x hx).trans (Nat.mul_le_mul_right 2 (square_small hend h2 y x hx))

end Gruppen2048.DoubleTwo

namespace Gruppen2048

theorem double_two_fourth (t : T) (h1 : layer t 1 = 2) (h2 : layer t 2 = 2) :
    layer t 3 ≤ 2 := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep t
  change layer (isoType a) 1 = 2 at h1
  change layer (isoType a) 2 = 2 at h2
  let R := Carrier a ⧸ series (Carrier a) 4
  have hend : series R 4 = ⊥ := (series_quotient_eq_bot_iff _ _).mpr le_rfl
  have he := LastPair.quotient_layer a (j := 1) (n := 4) (by decide)
  have hf := LastPair.quotient_layer a (j := 2) (n := 4) (by decide)
  have hg := LastPair.quotient_layer a (j := 3) (n := 4) le_rfl
  rw [h1] at he
  rw [h2] at hf
  rw [hend, Subgroup.card_bot, one_mul] at hg
  have hb : Nat.card (series R 3) ≤ 2 ^ 2 :=
    DoubleTwo.fourth_bound hend (DoubleTwo.A_index he) hf
  rw [hg] at hb
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb

end Gruppen2048
