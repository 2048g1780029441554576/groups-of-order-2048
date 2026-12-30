module

public import Gruppen2048.CubicSupportGroup

/-! Aufzählung der oberen Gruppe durch Konjugation von Klassenvertretern. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Pairing Wide Wide.Three

variable {r n e : ℕ}

def comp (as bs : List ℕ) : List ℕ := bs.map (applyBits as)

theorem comp_ok {d : ℕ} {a b : First d} {as bs : List ℕ} (ha : Encodes a as) (hb : Encodes b bs) :
    Encodes (a*b) (comp as bs) := by
  refine ⟨by rw [comp,List.length_map,hb.1],?_,fun i => ?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact applyBits_lt ha.2.1 y
  · have hi : i.val < bs.length := lt_of_lt_of_eq i.isLt hb.1.symm
    rw [comp,map_bang _ hi,ha.apply,← hb.2.2]
    rfl

def units (d : ℕ) : List ℕ := (List.range d).map (2^·)

theorem units_ok (d : ℕ) : Encodes (1 : First d) (units d) := by
  refine ⟨by simp [units],?_,fun i => ?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hy)
  · rw [units,map_bang _ (by simp),show (List.range d)[i.val]! = i.val by simp,
      deltaWords_unpack_pow]
    rfl

theorem encodes_eq {d : ℕ} {a b : First d} {as : List ℕ} (ha : Encodes a as) (hb : Encodes b as) :
    a = b := by
  have : a.toLinearMap = b.toLinearMap := by
    apply lift_hom_ext
    intro i
    rw [← Interval.unit_single_id]
    exact (ha.2.2 i).trans (hb.2.2 i).symm
  exact LinearEquiv.ext fun x => LinearMap.congr_fun this x

open scoped Classical in
/-- Der Basiswechsel zu gegebenen Spalten. -/
noncomputable def pick (d : ℕ) (as : List ℕ) : First d :=
  if h : ∃ a : First d, Encodes a as then h.choose else 1

theorem pick_eq {d : ℕ} {a : First d} {as : List ℕ} (h : Encodes a as) : pick d as = a := by
  have hh : ∃ a : First d, Encodes a as := ⟨a,h⟩
  rw [pick,dite_eq_left hh]
  exact encodes_eq hh.choose_spec h

abbrev Gens := List (List ℕ × List ℕ)

def conjCols (g : List ℕ × List ℕ) (as : List ℕ) : List ℕ := comp g.1 (comp as g.2)

def next (r : ℕ) (gs : Gens) (L : List (List ℕ)) (sp : List (List ℕ)) : List (List ℕ) :=
  (L.zip sp).flatMap fun p => p.2.map fun j => conjCols (gs.getD j (units r,units r)) p.1

/-- Die Klasse eines Vertreters, stufenweise. -/
def grow (r : ℕ) (gs : Gens) : List (List ℕ) → List (List (List ℕ)) → List (List ℕ)
  | L, [] => L
  | L, sp :: rest => L ++ grow r gs (next r gs L sp) rest

/-- Ein Vertreter samt Aufzählungsplan. -/
structure Cls where
  as : List ℕ
  sp : List (List (List ℕ))

def Cls.all (r : ℕ) (gs : Gens) (c : Cls) : List (List ℕ) := grow r gs [c.as] c.sp

def distinct (q : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | acc, x :: xs => !(acc.testBit (x % q)) && distinct q (acc ||| 2^(x % q)) xs

theorem distinct_ok (q : ℕ) (acc : ℕ) (xs : List ℕ) (h : distinct q acc xs = true) :
    xs.Nodup ∧ ∀ x ∈ xs, acc.testBit (x % q) = false := by
  induction xs generalizing acc with
  | nil => exact ⟨List.nodup_nil,fun x hx => by simp at hx⟩
  | cons x xs ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h3,h4⟩ := ih _ h2
    have h5 (y : ℕ) (hy : y ∈ xs) : acc.testBit (y % q) = false ∧ x % q ≠ y % q := by
      have := h4 y hy
      rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_false_iff] at this
      exact ⟨this.1,of_decide_eq_false this.2⟩
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (h5 x hx).2 rfl,h3⟩,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · simpa using h1
    · exact (h5 y hy).1

def key (as : List ℕ) : ℕ := as.foldr (fun x M => Nat.add x (Nat.mul 64 M)) 0

variable {s : Family (r+n) e}

def GensOk (s : Family (r+n) e) (gs : Gens) : Prop :=
  ∀ g ∈ gs, ∃ a : TopGroup s, Encodes a.val g.1 ∧ Encodes a.val⁻¹ g.2

theorem grow_ok {gs : Gens} (hg : GensOk s gs) (f : First r → ℕ)
    (hf : ∀ x a : TopGroup s, f (x.val*a.val*x.val⁻¹) = f a.val) (v : ℕ)
    (sp : List (List (List ℕ))) (L : List (List ℕ))
    (hL : ∀ y ∈ L, ∃ a : TopGroup s, Encodes a.val y ∧ f a.val = v) :
    ∀ y ∈ grow r gs L sp, ∃ a : TopGroup s, Encodes a.val y ∧ f a.val = v := by
  induction sp generalizing L with
  | nil => exact hL
  | cons p sp ih =>
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hL y hy
    · refine ih _ ?_ y hy
      intro z hz
      obtain ⟨⟨w,js⟩,hw,hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨a,ha,hv⟩ := hL w (List.of_mem_zip hw).1
      have hx : ∃ x : TopGroup s, Encodes x.val (gs.getD j (units r,units r)).1 ∧
          Encodes x.val⁻¹ (gs.getD j (units r,units r)).2 := by
        by_cases hj : j < gs.length
        · have he : gs.getD j (units r,units r) = gs[j] := by simp [List.getD,hj]
          rw [he]
          exact hg _ (List.getElem_mem hj)
        · have he : gs.getD j (units r,units r) = (units r,units r) := by simp [List.getD,hj]
          rw [he]
          exact ⟨1,units_ok r,units_ok r⟩
      obtain ⟨x,hx1,hx2⟩ := hx
      refine ⟨x*a*x⁻¹,?_,(hf x a).trans hv⟩
      have := comp_ok hx1 (comp_ok ha hx2)
      rw [← mul_assoc] at this
      exact this

theorem flat_sum {α : Type} (xs : List α) (f : α → List ℕ) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.sum_append,ih,List.map_cons,List.sum_cons]

/-- Die Zerlegung und die Summe über alle Klassen der oberen Gruppe. -/
theorem group_sum (hu : Upper s) {gs : Gens} (hg : GensOk s gs) (cl : List Cls) (q : ℕ)
    (hr : ∀ c ∈ cl, ∃ a : TopGroup s, Encodes a.val c.as)
    (hd : distinct q 0 ((cl.flatMap (Cls.all r gs)).map key) = true)
    (hc : Nat.card (parent s) = (cl.flatMap (Cls.all r gs)).length * (frames n n * 2^(r*n))) :
    ∃ D : BlockData s (coords r n) (Subtype.val : TopGroup s → First r),
      ∀ (h : ℕ) {xs : List (First n × ℕ)}, ClassList xs → parentMass s h =
        (cl.map fun c => (Cls.all r gs c).length * part D h xs (pick r c.as)).sum := by
  classical
  let := finite_basis r
  let all := cl.flatMap (Cls.all r gs)
  have hmem : ∀ y ∈ all, ∃ a : TopGroup s, Encodes a.val y := by
    intro y hy
    obtain ⟨c,hc,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨a,ha⟩ := hr c hc
    obtain ⟨b,hb,_⟩ := grow_ok hg (fun _ => 0) (fun _ _ => rfl) 0 c.sp [c.as]
      (fun z hz => ⟨a,(List.mem_singleton.mp hz) ▸ ha,rfl⟩) y hy
    exact ⟨b,hb⟩
  have hnd : all.Nodup := List.Nodup.of_map _ (distinct_ok q 0 _ hd).1
  let L := all.map (pick r)
  have hLn : L.Nodup := by
    refine List.Nodup.map_on (fun y hy z hz he => ?_) hnd
    obtain ⟨a,ha⟩ := hmem y hy
    obtain ⟨b,hb⟩ := hmem z hz
    rw [pick_eq ha,pick_eq hb] at he
    refine List.ext_getElem (ha.1.trans hb.1.symm) fun i h1 h2 => ?_
    have hi : i < r := lt_of_lt_of_eq h1 ha.1
    have e1 := ha.2.2 ⟨i,hi⟩
    have e2 := hb.2.2 ⟨i,hi⟩
    rw [he,e2] at e1
    change unpack r z[i]! = unpack r y[i]! at e1
    rw [getElem!_pos z i h2,getElem!_pos y i h1] at e1
    exact (unpack_inj (hb.2.1 _ (List.getElem_mem h2)) (ha.2.1 _ (List.getElem_mem h1)) e1).symm
  have hLm : ∀ a ∈ L, a ∈ TopGroup s := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,hb⟩ := hmem y hy
    rw [pick_eq hb]
    exact b.property
  have hLl : L.length = all.length := List.length_map _
  let A := (Set.toFinite (TopGroup s : Set (First r))).toFinset
  have hA : A.card = Nat.card (TopGroup s) :=
    (Nat.card_eq_card_finite_toFinset (Set.toFinite (TopGroup s : Set (First r)))).symm
  have hsub : L.toFinset ⊆ A := fun a ha =>
    (Set.Finite.mem_toFinset _).mpr (hLm a (List.mem_toFinset.mp ha))
  have hcL : L.toFinset.card = all.length := (List.toFinset_card_of_nodup hLn).trans hLl
  have hle : all.length ≤ Nat.card (TopGroup s) := by
    rw [← hcL,← hA]; exact Finset.card_le_card hsub
  have hpos : 0 < frames n n * 2^(r*n) := by
    rw [← lower_card]
    let := finite_basis n
    exact Nat.card_pos
  have hge : Nat.card (TopGroup s) ≤ all.length :=
    Nat.le_of_mul_le_mul_right ((top_card_le hu).trans_eq hc) hpos
  have heq : L.toFinset = A := Finset.eq_of_subset_of_card_le hsub (by rw [hA,hcL]; exact hge)
  have hiff (a : First r) : a ∈ L ↔ a ∈ TopGroup s := by
    rw [← List.mem_toFinset,heq]
    exact Set.Finite.mem_toFinset _
  have D := block_data hu (hc.le.trans (Nat.mul_le_mul_right _ hle))
  refine ⟨D,fun h xs hx => ?_⟩
  rw [mass_list D h hx L hLn hiff,List.map_map,List.map_flatMap,flat_sum]
  refine congrArg List.sum (List.map_congr_left fun c hcl => ?_)
  obtain ⟨a,ha⟩ := hr c hcl
  have hv := grow_ok hg (part D h xs) (part_conj D h xs) (part D h xs a.val) c.sp [c.as]
    (fun z hz => ⟨a,(List.mem_singleton.mp hz) ▸ ha,rfl⟩)
  rw [pick_eq ha]
  have hconst : (Cls.all r gs c).map (part D h xs ∘ pick r) =
      (Cls.all r gs c).map (fun _ => part D h xs a.val) := by
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨b,hb,hbv⟩ := hv y hy
    change part D h xs (pick r y) = _
    rw [pick_eq hb,hbv]
  rw [hconst,List.map_const',List.sum_replicate,smul_eq_mul]

#print axioms group_sum

end Gruppen2048.Binary.Third.Support
