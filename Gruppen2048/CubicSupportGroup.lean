module

public import Gruppen2048.CubicSupportBase
public import Gruppen2048.CubicWideAverage
public import Gruppen2048.CubicWideCoordinates

/-! Der Stabilisator eines Elternteils, dessen Formen nur von den ersten
`r` Koordinaten abhängen: Blockzerlegung und Summe über die Klassen der
oberen Gruppe. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Pairing Wide Wide.Three

variable {r n e : ℕ}

theorem parent_iff {d : ℕ} (s : Family d e) (P : First d) : P ∈ parent s ↔
    ∃ Q : First e, ∀ x, Q (quad s x) = quad s (P x) := middle_match_iff s s P

/-- Die Formen hängen nur von den ersten `r` Koordinaten ab. -/
def Upper (s : Family (r+n) e) : Prop :=
  ∀ x y : Vec (r+n), (coords r n x).1 = (coords r n y).1 → quad s x = quad s y

theorem coords_fst (x : Vec (r+n)) (i : Fin r) : (coords r n x).1 i = x (Fin.castAdd n i) := rfl

def upperOk (r m : ℕ) (ps : Places) (rs : List ℕ) : Bool :=
  (List.range m).all fun p => Nat.blt (ps[p]!).2 r || rs.all fun x => !x.testBit p

theorem upper_ok {m : ℕ} {ps : Places} (hp : GoodPlaces (r+n) m ps) {s : Family (r+n) e} {rs : List ℕ}
    (hr : SolveRows hp s rs) (h : upperOk r m ps rs = true) : Upper s := by
  intro x y hxy
  unfold quad cross
  refine Finset.sum_congr rfl fun q _ => ?_
  let p := (placesEquiv hp).symm q
  have hq : placesEquiv hp p = q := Equiv.apply_symm_apply _ _
  have hg := places_get hp p
  rw [hq] at hg
  have hh := List.all_eq_true.mp h p.val (List.mem_range.mpr p.isLt)
  rcases Bool.or_eq_true_iff.mp hh with h1 | h1
  · have h2 : q.val.2.val < r := by
      have := Nat.blt_eq.mp h1
      rwa [hg] at this
    have h3 : q.val.1.val < r := lt_of_le_of_lt q.property h2
    have e1 : x q.val.1 = y q.val.1 := congrFun hxy ⟨_,h3⟩
    have e2 : x q.val.2 = y q.val.2 := congrFun hxy ⟨_,h2⟩
    rw [e1,e2]
  · have hc : coeff s q = 0 := by
      funext k
      have hk : k.val < rs.length := lt_of_lt_of_eq k.isLt hr.1.symm
      have h2 := hr.2 k p
      rw [hq] at h2
      have h3 := List.all_eq_true.mp h1 rs[k.val]! (by
        rw [getElem!_pos rs k.val hk]; exact List.getElem_mem hk)
      have h4 : (rs[k.val]!).testBit p.val = false := by simpa using h3
      change s.val k q = 0
      rw [← h2,unpack,h4]
      rfl
    rw [hc,smul_zero,smul_zero]

/-- Der obere Block als Homomorphismus. -/
def topHom (r n : ℕ) : First r →* First (r+n) where
  toFun a := block (coords r n) a 1 0
  map_one' := by
    refine LinearEquiv.ext fun x => (coords r n).injective ?_
    rw [block_apply]
    exact Prod.ext rfl (zero_add _)
  map_mul' a b := by
    refine LinearEquiv.ext fun x => (coords r n).injective ?_
    change _ = coords r n (block (coords r n) a 1 0 (block (coords r n) b 1 0 x))
    rw [block_apply,block_apply,block_apply]
    have h1 (w : Vec n) : (1 : First n) w = w := rfl
    have h0 (w : Vec r) : (0 : Lower r n) w = 0 := rfl
    refine Prod.ext rfl ?_
    simp only [h1,h0,zero_add]

variable (s : Family (r+n) e)

def TopGroup : Subgroup (First r) := (parent s).comap (topHom r n)

variable {s}

theorem block_mem (hu : Upper s) (a : TopGroup s) (c : First n) (b : Lower r n) :
    block (coords r n) a.val c b ∈ parent s := by
  obtain ⟨Q,hQ⟩ := (parent_iff s _).mp a.property
  refine (parent_iff s _).mpr ⟨Q,fun x => (hQ x).trans (hu _ _ ?_)⟩
  change (coords r n (block (coords r n) a.val 1 0 x)).1 = _
  rw [block_apply,block_apply]

theorem lower_card (r n : ℕ) : Nat.card (First n × Lower r n) = frames n n * 2^(r*n) := by
  let := finite_basis n
  rw [Nat.card_prod,basis_count,Module.natCard_eq_pow_finrank (K := F),
    Nat.card_zmod,Module.finrank_linearMap,Interval.finrank_vec_frames,Interval.finrank_vec_frames]

/-- Die Blockzerlegung ist vollständig, sobald die Ordnungen übereinstimmen. -/
theorem block_data (hu : Upper s)
    (hc : Nat.card (parent s) ≤ Nat.card (TopGroup s) * (frames n n * 2^(r*n))) :
    BlockData s (coords r n) (Subtype.val : TopGroup s → First r) := by
  let := finite_basis n
  let := finite_basis r
  let := finite_basis (r+n)
  let f : TopGroup s × First n × Lower r n → parent s :=
    fun p => ⟨block (coords r n) p.1.val p.2.1 p.2.2,block_mem hu _ _ _⟩
  have hf : Function.Injective f := by
    rintro ⟨i,c,b⟩ ⟨j,g,t⟩ he
    obtain ⟨hi,hc,hb⟩ := block_eq (coords r n) (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext hi) (Prod.ext hc hb)
  have hcard : Nat.card (TopGroup s × First n × Lower r n) =
      Nat.card (TopGroup s) * (frames n n * 2^(r*n)) := by rw [Nat.card_prod,lower_card]
  have hb : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨hf,le_antisymm (Nat.card_le_card_of_injective f hf) (hcard ▸ hc)⟩
  refine ⟨Subtype.val_injective,fun P => ⟨fun hP => ?_,?_⟩⟩
  · obtain ⟨⟨a,c,b⟩,he⟩ := hb.2 ⟨P,hP⟩
    refine ⟨a,fun x => ?_⟩
    have : P = block (coords r n) a.val c b := (congrArg Subtype.val he).symm
    rw [this,block_apply]
  · rintro ⟨a,ha⟩
    obtain ⟨c,b,rfl⟩ := exists_block (coords r n) P a.val ha
    exact block_mem hu a c b

theorem top_card_le (hu : Upper s) :
    Nat.card (TopGroup s) * (frames n n * 2^(r*n)) ≤ Nat.card (parent s) := by
  let := finite_basis n
  let := finite_basis r
  let := finite_basis (r+n)
  let f : TopGroup s × First n × Lower r n → parent s :=
    fun p => ⟨block (coords r n) p.1.val p.2.1 p.2.2,block_mem hu _ _ _⟩
  have hf : Function.Injective f := by
    rintro ⟨i,c,b⟩ ⟨j,g,t⟩ he
    obtain ⟨hi,hc,hb⟩ := block_eq (coords r n) (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext hi) (Prod.ext hc hb)
  rw [← lower_card,← Nat.card_prod]
  exact Nat.card_le_card_of_injective f hf

section Classes

variable (D : BlockData s (coords r n) (Subtype.val : TopGroup s → First r))

/-- Die Summe über den unteren Block hängt nur von der Klasse in der oberen Gruppe ab. -/
theorem lowerSum_top (h : ℕ) (x a : TopGroup s) (c : First n) :
    D.lowerSum h (x*a*x⁻¹) c = D.lowerSum h a c := by
  let := Fintype.ofFinite (Lower r n)
  let E : Equiv.Perm (Lower r n) :=
    { toFun := fun b => b.comp x.val.toLinearMap
      invFun := fun b => b.comp x.val.symm.toLinearMap
      left_inv := fun b => LinearMap.ext fun v => congrArg b (x.val.apply_symm_apply v)
      right_inv := fun b => LinearMap.ext fun v => congrArg b (x.val.symm_apply_apply v) }
  unfold BlockData.lowerSum
  rw [← Equiv.sum_comp E (fun b => parentScore h (D.element a c b))]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine (parentScore_conj h _ _ (isConj_iff.mpr ⟨D.element x 1 0,?_⟩)).symm
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  apply (coords r n).injective
  change coords r n (block (coords r n) x.val 1 0 (block (coords r n) a.val c (E b) v)) =
    coords r n (block (coords r n) (x*a*x⁻¹).val c b (block (coords r n) x.val 1 0 v))
  simp only [block_apply]
  have h1 (w : Vec n) : (1 : First n) w = w := rfl
  have h0 (w : Vec r) : (0 : Lower r n) w = 0 := rfl
  have hx (w : Vec r) : (x*a*x⁻¹).val (x.val w) = x.val (a.val w) := by
    change x.val (a.val (x.val.symm (x.val w))) = _
    rw [x.val.symm_apply_apply]
  simp only [h1,h0,zero_add,hx]
  rfl

open scoped Classical in
/-- Der Beitrag eines Elements der oberen Gruppe. -/
noncomputable def part (h : ℕ) (xs : List (First n × ℕ)) (a : First r) : ℕ :=
  if ha : a ∈ TopGroup s then (xs.map fun p => p.2 * D.lowerSum h ⟨a,ha⟩ p.1).sum else 0

theorem part_eq (h : ℕ) (xs : List (First n × ℕ)) (a : TopGroup s) :
    part D h xs a.val = (xs.map fun p => p.2 * D.lowerSum h a p.1).sum := by
  rw [part,dite_eq_left a.property]

theorem part_conj (h : ℕ) (xs : List (First n × ℕ)) (x a : TopGroup s) :
    part D h xs (x.val*a.val*x.val⁻¹) = part D h xs a.val := by
  have := part_eq D h xs (x*a*x⁻¹)
  rw [part_eq]
  refine this.trans (congrArg List.sum (List.map_congr_left fun p _ => ?_))
  rw [lowerSum_top]

/-- Eine vollständige Liste der oberen Gruppe genügt. -/
theorem mass_list (h : ℕ) {xs : List (First n × ℕ)} (hc : ClassList xs) (L : List (First r))
    (hn : L.Nodup) (hm : ∀ a, a ∈ L ↔ a ∈ TopGroup s) :
    parentMass s h = (L.map (part D h xs)).sum := by
  classical
  let := finite_basis r
  let := Fintype.ofFinite (TopGroup s)
  rw [D.parentMass_eq h hc,← List.sum_toFinset _ hn]
  refine Finset.sum_bij (fun a _ => a.val) (fun a _ => ?_) (fun a _ b _ he => Subtype.ext he)
    (fun a ha => ?_) (fun a _ => (part_eq D h xs a).symm)
  · exact List.mem_toFinset.mpr ((hm _).mpr a.property)
  · exact ⟨⟨a,(hm a).mp (List.mem_toFinset.mp ha)⟩,Finset.mem_univ _,rfl⟩

end Classes

#print axioms block_data
#print axioms mass_list

end Gruppen2048.Binary.Third.Support
