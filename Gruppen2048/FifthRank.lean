module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-! Ordnung einer über ℤ/4 von Zeilen erzeugten Gruppe, im Kernel berechenbar.
Eine Zeile (a,b) steht für die Folge a_i + 2 b_i in ℤ/4 (Bits von a und b).
`order_sound`: liefert die Elimination `some m`, so hat das Erzeugnis genau 2^m Elemente. -/

@[expose] public section

namespace Gruppen2048.Fifth

abbrev Seq := ℕ → ZMod 4

def lift4 : Bool → Bool → ZMod 4
  | false,false => 0
  | true,false => 1
  | false,true => 2
  | true,true => 3

def row (x : ℕ × ℕ) : Seq := fun i => lift4 (x.1.testBit i) (x.2.testBit i)

def plus (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 ^^^ b.1,(a.2 ^^^ b.2) ^^^ (a.1 &&& b.1))

theorem row_plus (a b : ℕ × ℕ) : row (plus a b) = row a + row b := by
  funext i
  simp only [row,plus,Pi.add_apply,Nat.testBit_xor,Nat.testBit_and]
  cases a.1.testBit i <;> cases a.2.testBit i <;> cases b.1.testBit i <;>
    cases b.2.testBit i <;> decide

/-- Vielfache einer Zeile: 0, y, 2y, 3y. -/
def twice (y : ℕ × ℕ) : ℕ × ℕ := (0,y.1)

theorem row_twice (y : ℕ × ℕ) : row (twice y) = row y + row y := by
  funext i
  simp only [row,twice,Pi.add_apply,Nat.zero_testBit]
  cases y.1.testBit i <;> cases y.2.testBit i <;> decide

/-- Zeile x um das passende Vielfache von y vermindert, y hat an Stelle k eine 1. -/
def clear (k : ℕ) (y y2 y3 x : ℕ × ℕ) : ℕ × ℕ :=
  match x.1.testBit k,x.2.testBit k with
  | false,false => x
  | true,false => plus x y3
  | false,true => plus x y2
  | true,true => plus x y

theorem clear_spec (k : ℕ) (y x : ℕ × ℕ) (hy : row y k = 1) :
    row (clear k y (twice y) (plus y (twice y)) x) k = 0 ∧
      ∃ c : ℕ, row (clear k y (twice y) (plus y (twice y)) x) = row x + c • row y := by
  have hx : row x k = lift4 (x.1.testBit k) (x.2.testBit k) := rfl
  unfold clear
  cases h1 : x.1.testBit k <;> cases h2 : x.2.testBit k <;> rw [h1,h2] at hx
  · exact ⟨hx,0,by simp⟩
  · refine ⟨?_,2,by rw [row_plus,row_twice,two_nsmul]⟩
    simp only [row_plus,row_twice,Pi.add_apply,hx,hy]; decide
  · refine ⟨?_,3,by simp only [row_plus,row_twice]; rw [succ_nsmul',two_nsmul]⟩
    simp only [row_plus,row_twice,Pi.add_apply,hx,hy]; decide
  · refine ⟨?_,1,by rw [row_plus,one_nsmul]⟩
    simp only [row_plus,Pi.add_apply,hx,hy]; decide

/-- Abspalten eines Pivots. -/
theorem card_pivot {A : Type*} [AddCommGroup A] (e : A →+ ZMod 4) (y : A) (N : AddSubgroup A)
    (hN : ∀ x ∈ N, e x = 0) (hy : ∀ n : ℤ, e (n • y) = 0 → n • y = 0) :
    Nat.card (AddSubgroup.zmultiples y ⊔ N : AddSubgroup A) =
      Nat.card (AddSubgroup.zmultiples (e y)) * Nat.card N := by
  let H := AddSubgroup.zmultiples y ⊔ N
  let g : H →+ ZMod 4 := e.comp H.subtype
  have hr : g.range = AddSubgroup.zmultiples (e y) := by
    ext z
    constructor
    · rintro ⟨⟨x,hx⟩,rfl⟩
      obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hx
      obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨n,?_⟩
      change n • e y = e (n • y + b)
      rw [map_add,hN b hb,add_zero,map_zsmul]
    · intro hz
      obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
      exact ⟨⟨n • y,AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples_iff.mpr ⟨n,rfl⟩)⟩,
        map_zsmul e n y⟩
  have hk : g.ker = N.addSubgroupOf H := by
    ext ⟨x,hx⟩
    rw [AddSubgroup.mem_addSubgroupOf]
    constructor
    · intro h
      obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hx
      obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
      have h' : e (n • y + b) = 0 := h
      rw [map_add,hN b hb,add_zero] at h'
      change n • y + b ∈ N
      rw [hy n h',zero_add]
      exact hb
    · intro h
      exact hN x h
  have hc := g.ker.card_mul_index
  rw [AddSubgroup.index_ker,hr,hk,
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (le_sup_right : N ≤ H)).toEquiv] at hc
  rw [← hc,mul_comm]

def span (l : List (ℕ × ℕ)) : AddSubgroup Seq := AddSubgroup.closure {z | ∃ x ∈ l, row x = z}

theorem row_mem {l : List (ℕ × ℕ)} {x} (h : x ∈ l) : row x ∈ span l :=
  AddSubgroup.subset_closure ⟨x,h,rfl⟩

/-- Ersetzt man alle Zeilen durch bereinigte, bleibt das Erzeugnis zusammen mit y gleich. -/
theorem span_split (l m : List (ℕ × ℕ)) (y : Seq) (hy : y ∈ span l)
    (h1 : ∀ x ∈ l, ∃ z ∈ span m, ∃ c : ℕ, z = row x + c • y)
    (h2 : ∀ z ∈ m, ∃ x ∈ l, ∃ c : ℕ, row z = row x + c • y) :
    span l = AddSubgroup.zmultiples y ⊔ span m := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,c,hc⟩ := h1 x hx
    have : row x = -(c • y) + z := by
      rw [hc,add_comm (row x),neg_add_cancel_left]
    rw [this]
    exact AddSubgroup.add_mem_sup
      (neg_mem (nsmul_mem (AddSubgroup.mem_zmultiples y) c)) hz
  · refine sup_le ((AddSubgroup.zmultiples_le).mpr hy) ((AddSubgroup.closure_le _).mpr ?_)
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,c,hc⟩ := h2 z hz
    rw [hc]
    exact add_mem (row_mem hx) (nsmul_mem hy c)

/-- Zweite Phase: nur noch Zeilen 2b. -/
def rank2 : ℕ → List ℕ → ℕ → Option ℕ
  | _,[],o => some o
  | 0,_::_,_ => none
  | n+1,y::h,o =>
    if y = 0 then rank2 n h o else
      rank2 n (h.map fun x => if x.testBit y.log2 then x ^^^ y else x) (o+1)

def order4 : ℕ → List (ℕ × ℕ) → ℕ → Option ℕ
  | 0,_,_ => none
  | n+1,rows,o =>
    match rows.find? fun r => r.1 != 0 with
    | none => rank2 200 (rows.map Prod.snd) o
    | some z =>
      let k := z.1.log2
      let y := if z.2.testBit k then plus z (twice z) else z
      let y2 := twice y
      order4 n ((rows.map (clear k y y2 (plus y y2))).filter fun r => r.1 != 0 || r.2 != 0) (o+2)

theorem row_zero : row (0,0) = 0 := by funext i; simp [row,lift4]

theorem four_row (y : ℕ × ℕ) (n : ℤ) (k : ℕ) (hy : row y k = 1) (h : (n • row y) k = 0) :
    n • row y = 0 := by
  rw [Pi.smul_apply,hy,zsmul_one] at h
  funext i
  rw [Pi.smul_apply,zsmul_eq_mul,h,zero_mul,Pi.zero_apply]

def evalAt (k : ℕ) : Seq →+ ZMod 4 := Pi.evalAddMonoidHom (fun _ => ZMod 4) k

theorem card_one : Nat.card (AddSubgroup.zmultiples (1 : ZMod 4)) = 4 := by
  rw [Nat.card_zmultiples,ZMod.addOrderOf_one]

theorem card_two : Nat.card (AddSubgroup.zmultiples (2 : ZMod 4)) = 2 := by
  rw [Nat.card_zmultiples]
  exact addOrderOf_eq_prime (by decide) (by decide)

theorem row_xor (x y : ℕ) : row (0,x ^^^ y) = row (0,x) + row (0,y) := by
  rw [← row_plus]; simp [plus]

theorem rank2_sound (n : ℕ) : ∀ (l : List ℕ) (o m : ℕ), rank2 n l o = some m →
    2^m = 2^o * Nat.card (span (l.map fun b => (0,b))) := by
  induction n with
  | zero =>
    intro l o m h
    cases l with
    | nil => cases h; simp [span]
    | cons => cases h
  | succ n ih =>
    intro l o m h
    cases l with
    | nil => cases h; simp [span]
    | cons y l =>
      rw [rank2] at h
      split at h
      · rename_i hy
        rw [ih l o m h]
        congr 3
        subst hy
        apply le_antisymm
        · refine AddSubgroup.closure_mono ?_
          rintro _ ⟨x,hx,rfl⟩
          exact ⟨x,List.mem_cons_of_mem _ hx,rfl⟩
        · refine (AddSubgroup.closure_le _).mpr ?_
          rintro _ ⟨x,hx,rfl⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · rw [row_zero]; exact zero_mem _
          · exact row_mem hx
      · rename_i hy
        have hb : y.testBit y.log2 = true := Nat.testBit_log2 hy
        have hk : row (0,y) y.log2 = 2 := by simp [row,hb,lift4]
        have h2 : row (0,y) + row (0,y) = 0 := by rw [← row_xor,Nat.xor_self,row_zero]
        have key := span_split ((y::l).map fun b => (0,b))
          ((l.map fun x => if x.testBit y.log2 then x ^^^ y else x).map fun b => (0,b))
          (row (0,y)) (row_mem (by simp)) (by
            intro x hx
            obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hx
            rcases List.mem_cons.mp hb' with rfl | hl
            · exact ⟨0,zero_mem _,1,by rw [one_nsmul,h2]⟩
            · refine ⟨_,row_mem (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨b,hl,rfl⟩,rfl⟩),?_⟩
              split
              · exact ⟨1,by rw [one_nsmul,row_xor]⟩
              · exact ⟨0,by simp⟩) (by
            intro z hz
            obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hz
            obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb'
            refine ⟨(0,x),List.mem_map.mpr ⟨x,List.mem_cons_of_mem _ hx,rfl⟩,?_⟩
            split
            · exact ⟨1,by rw [one_nsmul,row_xor]⟩
            · exact ⟨0,by simp⟩)
        rw [key,card_pivot (evalAt y.log2) (row (0,y)) _ ?_ ?_,ih _ _ _ h]
        · change _ = 2^o * (Nat.card (AddSubgroup.zmultiples (row (0,y) y.log2)) * _)
          rw [hk,card_two,pow_succ,mul_assoc]
        · intro x hx
          refine (AddSubgroup.closure_le (evalAt y.log2).ker).mpr ?_ hx
          rintro _ ⟨z,hz,rfl⟩
          obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hz
          obtain ⟨x,-,rfl⟩ := List.mem_map.mp hb'
          change row _ y.log2 = 0
          cases hx : x.testBit y.log2 <;> simp [row,hx,hb,lift4,Nat.testBit_xor]
        · intro n hn
          rcases Int.even_or_odd' n with ⟨c,rfl | rfl⟩
          · rw [mul_comm,mul_zsmul,two_zsmul,h2,zsmul_zero]
          · exfalso
            rw [add_zsmul,mul_comm,mul_zsmul,two_zsmul,h2,zsmul_zero,zero_add,one_zsmul] at hn
            change row (0,y) y.log2 = 0 at hn
            rw [hk] at hn
            exact absurd hn (by decide)

theorem order4_sound (n : ℕ) : ∀ (l : List (ℕ × ℕ)) (o m : ℕ), order4 n l o = some m →
    2^m = 2^o * Nat.card (span l) := by
  induction n with
  | zero => intro l o m h; cases h
  | succ n ih =>
    intro l o m h
    rw [order4] at h
    split at h
    · rename_i hf
      rw [rank2_sound _ _ _ _ h,List.map_map]
      congr 3
      have : (l.map ((fun b => ((0 : ℕ),b)) ∘ Prod.snd)) = l := by
        conv_rhs => rw [← List.map_id l]
        refine List.map_congr_left fun x hx => ?_
        have := List.find?_eq_none.mp hf x hx
        have hx0 : x.1 = 0 := by simpa using this
        exact Prod.ext hx0.symm rfl
      rw [this]
    · rename_i z hf
      have hz : z ∈ l := List.mem_of_find?_eq_some hf
      have hz1 : z.1 ≠ 0 := by simpa using List.find?_some hf
      have hb := Nat.testBit_log2 hz1
      set k := z.1.log2
      set y := if z.2.testBit k then plus z (twice z) else z with hydef
      have hy : row y k = 1 := by
        rw [hydef]
        split
        · rename_i h2
          rw [row_plus,row_twice]
          simp only [Pi.add_apply,row,hb,h2,lift4]
          decide
        · rename_i h2
          simp [row,hb,h2,lift4]
      have hyl : row y ∈ span l := by
        rw [hydef]
        split
        · rw [row_plus,row_twice]
          exact add_mem (row_mem hz) (add_mem (row_mem hz) (row_mem hz))
        · exact row_mem hz
      have key := span_split l ((l.map (clear k y (twice y) (plus y (twice y)))).filter
          fun r => r.1 != 0 || r.2 != 0) (row y) hyl (by
            intro x hx
            obtain ⟨-,c,hc⟩ := clear_spec k y x hy
            refine ⟨_,?_,c,hc⟩
            by_cases h0 : clear k y (twice y) (plus y (twice y)) x = (0,0)
            · rw [h0,row_zero]; exact zero_mem _
            · refine row_mem (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩)
              by_contra hn
              refine h0 (Prod.ext ?_ ?_) <;> simp_all) (by
            intro w hw
            obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hw).1
            obtain ⟨-,c,hc⟩ := clear_spec k y x hy
            exact ⟨x,hx,c,hc⟩)
      rw [key,card_pivot (evalAt k) (row y) _ ?_ ?_,ih _ _ _ h]
      · change _ = 2^o * (Nat.card (AddSubgroup.zmultiples (row y k)) * _)
        rw [hy,card_one,pow_add,mul_assoc,show (2 : ℕ)^2 = 4 from rfl]
      · intro x hx
        refine (AddSubgroup.closure_le (evalAt k).ker).mpr ?_ hx
        rintro _ ⟨w,hw,rfl⟩
        obtain ⟨x,-,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hw).1
        exact (clear_spec k y x hy).1
      · intro n hn
        exact four_row y n k hy hn

/-- Die im Kernel berechnete Zahl ist die Ordnung des Erzeugnisses. -/
theorem order_sound (n : ℕ) (l : List (ℕ × ℕ)) (m : ℕ) (h : order4 n l 0 = some m) :
    Nat.card (span l) = 2^m := by
  rw [order4_sound n l 0 m h,pow_zero,one_mul]

end Gruppen2048.Fifth
