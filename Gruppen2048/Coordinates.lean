module

public import Gruppen2048.Lower
public import Gruppen2048.Parent

/-!
Quadrate in einer Gruppe der Exponent-2-Klasse 2 liefern eine wohldefinierte
quadratische Abbildung. Die Polarisierung ist ein Kommutator. Der Bildraum
erzeugt P₁. Die beiden Dimensionen sind über das Profil festgelegt.
-/

@[expose] public section

namespace Gruppen2048.Binary
open scoped commutatorElement

variable {G : Type} [Group G] {d k : ℕ}

abbrev V (n : ℕ) := Multiplicative (Vec n)
abbrev P (G : Type) [Group G] := series G 1
abbrev Q (G : Type) [Group G] := G ⧸ P G

theorem vector_card (r : ℕ) : Nat.card (V r) = 2 ^ r := by
  change Nat.card (Fin r → ZMod 2) = 2 ^ r
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]

theorem vector_sq (v : V d) : v ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  change (2 : ℕ) • v.toAdd = 0
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rfl

theorem sq_mem (x : G) : x ^ 2 ∈ P G := pow_mem_series x 1

def squaring (x : G) : P G := ⟨x ^ 2, sq_mem x⟩

theorem quotient_sq (x : Q G) : x ^ 2 = 1 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  change QuotientGroup.mk' (P G) y ^ 2 = 1
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (sq_mem y)

theorem squaring_congr (he : series G 2 = ⊥) {x y : G} (h : (x : Q G) = (y : Q G)) :
    squaring x = squaring y := by
  have ha := QuotientGroup.eq_iff_div_mem.mp h
  obtain ⟨h2, hc⟩ := (series_succ_eq_bot_iff 1).mp he
  have hcomm : Commute (x / y) y := (Subgroup.mem_center_iff.mp (hc ha) y).symm
  apply Subtype.ext
  change x ^ 2 = y ^ 2
  calc
    _ = (x / y * y) ^ 2 := by rw [div_mul_cancel]
    _ = y ^ 2 := by rw [hcomm.mul_pow, h2 _ ha, one_mul]

theorem comm_mem (x y : G) : ⁅x, y⁆ ∈ P G := by
  exact le_sup_right (a := Subgroup.closure ((fun g : G => g ^ 2) '' (series G 0 : Set G)))
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))

def bracket (x y : G) : P G := ⟨⁅x,y⁆, comm_mem x y⟩

theorem sq_mul (he : series G 2 = ⊥) (x y : G) :
    squaring (x*y) = bracket y x * squaring x * squaring y := by
  have hc := ((series_succ_eq_bot_iff 1).mp he).2
  have h := Subgroup.mem_center_iff.mp (hc (comm_mem y x)) x
  have hm : y * x = ⁅y,x⁆ * (x * y) := by
    simp [commutatorElement_def, mul_assoc]
  apply Subtype.ext
  change (x * y) ^ 2 = ⁅y,x⁆ * x ^ 2 * y ^ 2
  calc
    _ = x * (y * x) * y := by simp [sq, mul_assoc]
    _ = _ := by rw [hm, ← mul_assoc, h]; simp only [sq, mul_assoc]

theorem bracket_add (he : series G 2 = ⊥) (x y z : G) :
    bracket z (x*y) = bracket z x * bracket z y := by
  have hc := ((series_succ_eq_bot_iff 1).mp he).2
  have h := Subgroup.mem_center_iff.mp (hc (comm_mem z y)) x
  apply Subtype.ext
  change ⁅z, x*y⁆ = ⁅z,x⁆ * ⁅z,y⁆
  rw [commutatorElement_mul_right_eq_mul_conj]
  rw [mul_assoc _ x, h, ← mul_assoc, mul_inv_cancel_right]

/-- Koordinatensysteme auf den beiden Schichten. -/
structure Coordinates (G : Type) [Group G] (d k : ℕ) where
  target : P G ≃* V k
  source : Q G ≃* V d

namespace Coordinates

variable (C : Coordinates G d k)

def proj (x : G) : Vec d := (C.source (x : Q G)).toAdd

def value (u : P G) : Vec k := (C.target u).toAdd

theorem proj_add (x y : G) : C.proj (x*y) = C.proj x + C.proj y := by
  unfold proj
  rw [QuotientGroup.mk_mul, map_mul]
  rfl

theorem value_add (x y : P G) : C.value (x*y) = C.value x + C.value y := by
  unfold value
  rw [map_mul]
  rfl

theorem surj : Function.Surjective C.proj :=
  Multiplicative.toAdd.surjective.comp (C.source.surjective.comp QuotientGroup.mk_surjective)

noncomputable def q (v : Vec d) : Vec k := C.value (squaring (C.surj v).choose)

theorem q_proj (he : series G 2 = ⊥) (x : G) :
    C.q (C.proj x) = C.value (squaring x) := by
  exact congrArg C.value (squaring_congr he
    (C.source.injective (Multiplicative.toAdd.injective (C.surj _).choose_spec)))

theorem q_zero (he : series G 2 = ⊥) : C.q 0 = 0 := by
  have h1 : C.proj 1 = 0 := by simp [proj]
  have h2 : squaring (1 : G) = 1 := Subtype.ext (one_pow _)
  rw [← h1, C.q_proj he, h2]
  simp [value]

theorem q_diff (he : series G 2 = ⊥) (x y : G) :
    C.q (C.proj x + C.proj y) - C.q (C.proj x) - C.q (C.proj y) = C.value (bracket y x) := by
  rw [← C.proj_add, C.q_proj he, C.q_proj he, C.q_proj he, sq_mul he, C.value_add, C.value_add,
    sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]

theorem q_polar (he : series G 2 = ⊥) (x y z : Vec d) :
    C.q (x+y+z) - C.q (x+y) - C.q z =
      (C.q (x+z) - C.q x - C.q z) + (C.q (y+z) - C.q y - C.q z) := by
  obtain ⟨a, rfl⟩ := C.surj x
  obtain ⟨b, rfl⟩ := C.surj y
  obtain ⟨c, rfl⟩ := C.surj z
  rw [← C.proj_add a b, C.q_diff he, C.q_diff he, C.q_diff he, bracket_add he, C.value_add]

theorem q_span (he : series G 2 = ⊥) : AddSubgroup.closure (Set.range C.q) = ⊤ := by
  let L := AddSubgroup.closure (Set.range C.q)
  let H : Subgroup (P G) := {
    carrier := {u | C.value u ∈ L}
    one_mem' := by change C.value 1 ∈ L; simp [value]
    mul_mem' := by
      intro x y hx hy
      change C.value _ ∈ L
      rw [C.value_add]
      exact L.add_mem hx hy
    inv_mem' := by
      intro x hx
      change C.value x⁻¹ ∈ L
      unfold value
      rw [map_inv]
      exact L.neg_mem hx
  }
  have le : P G ≤ H.map (P G).subtype := by
    calc
      P G = Subgroup.closure {y : G | ∃ x : G, y = x ^ 2} := series_one_eq
      _ ≤ H.map (P G).subtype := by
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨x, rfl⟩
        refine ⟨squaring x, ?_, rfl⟩
        exact AddSubgroup.subset_closure ⟨C.proj x, C.q_proj he x⟩
  apply (AddSubgroup.eq_top_iff' _).mpr
  intro v
  obtain ⟨x, hx⟩ := C.target.surjective (Multiplicative.ofAdd v)
  obtain ⟨u, hu, heq⟩ := le x.property
  have : u = x := Subtype.ext heq
  subst u
  change C.value x ∈ L at hu
  rw [value, hx] at hu
  exact hu

end Coordinates

theorem quotient_card [Finite G] (hc : Nat.card G = 2 ^ (d+k)) (hk : Nat.card (P G) = 2 ^ k) :
    Nat.card (Q G) = 2 ^ d := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := P G))
  rw [← (P G).card_eq_card_quotient_mul_card_subgroup, hk, ← pow_add, hc]

theorem coordinates_exist [Finite G] (he : series G 2 = ⊥) (hc : Nat.card G = 2 ^ (d+k))
    (hk : Nat.card (P G) = 2 ^ k) : Nonempty (Coordinates G d k) := by
  obtain ⟨a⟩ := elementary_iso (hk.trans (vector_card k).symm)
    (series_last_elementary (i := 1) he).2.2.2 vector_sq
  obtain ⟨b⟩ := elementary_iso ((quotient_card hc hk).trans (vector_card d).symm)
    quotient_sq vector_sq
  exact ⟨⟨a, b⟩⟩

/-- Profil und Ordnungen ergeben die Voraussetzungen der Koordinatenwahl. -/
theorem profile_info (a : Law 2048) (hp : profile (isoType a) = [d,k]) :
    series (Carrier a) 2 = ⊥ ∧ d + k = 11 ∧ 0 < k ∧ Nat.card (P (Carrier a)) = 2 ^ k := by
  have hs := profile_sum (isoType a)
  have hc := (profile_length (isoType a)).symm
  have hpos := profile_positive (isoType a)
  rw [hp, List.sum_cons, List.sum_singleton] at hs
  rw [hp] at hc hpos
  change height (isoType a) = 2 at hc
  have he := (height_mk_le a 2).mp hc.le
  refine ⟨he, hs, hpos k (by simp), ?_⟩
  rw [profile, hc, show List.range 2 = [0,1] from rfl, List.map_cons,
    List.map_singleton, List.cons.injEq, List.cons.injEq] at hp
  have heq := hp.2.1
  change weight (isoType a) 1 - weight (isoType a) 2 = k at heq
  rw [(weight_zero_iff a 2).mpr he, Nat.sub_zero] at heq
  rw [P, order_series, heq]

/-- Für die konstruierten Gruppen sind die Projektionen selbst die passenden
Koordinaten. Dieser Satz identifiziert auch die Quadrate in diesen Koordinaten. -/
theorem twist_coordinates (s : Family d k) :
    ∃ C : Coordinates (Twist s) d k, C.q = quad s := by
  let f : Twist s →* V d := {
    toFun := fun g => Multiplicative.ofAdd g.2
    map_one' := rfl
    map_mul' := fun _ _ => rfl
  }
  have hf : Function.Surjective f := fun y => ⟨(0, y.toAdd), rfl⟩
  have le : P (Twist s) ≤ f.ker := by
    rw [← Subgroup.map_eq_bot_iff, P, series_map f hf, series_one_iff]
    exact vector_sq
  have h0 (x : P (Twist s)) : x.val.2 = 0 := le x.property
  let g : P (Twist s) →* V k := {
    toFun := fun x => Multiplicative.ofAdd x.val.1
    map_one' := rfl
    map_mul' := by
      intro x y
      change Multiplicative.ofAdd (x.val.1 + y.val.1 + cross s x.val.2 y.val.2) =
        Multiplicative.ofAdd (x.val.1 + y.val.1)
      simp [h0 x, cross]
  }
  have hk := twist_first s (quad_span s)
  have hg : Function.Bijective g := by
    let := Fintype.ofFinite (P (Twist s))
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun x y h => Subtype.ext (Prod.ext (Multiplicative.ofAdd.injective h)
      ((h0 x).trans (h0 y).symm)), ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, vector_card]
    exact hk
  let b := QuotientGroup.lift (P (Twist s)) f le
  have hb : Function.Bijective b := by
    let := Fintype.ofFinite (Q (Twist s))
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro v
      obtain ⟨x, rfl⟩ := hf v
      exact ⟨(x : Q (Twist s)), QuotientGroup.lift_mk _ le x⟩
    · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, vector_card]
      exact quotient_card (twist_card s) hk
  let C : Coordinates (Twist s) d k := ⟨MulEquiv.ofBijective g hg, MulEquiv.ofBijective b hb⟩
  refine ⟨C, ?_⟩
  funext x
  obtain ⟨y, rfl⟩ := C.surj x
  rw [C.q_proj (twist_second s)]
  change (y ^ 2).1 = quad s y.2
  rw [twist_square]
  rfl

end Gruppen2048.Binary
