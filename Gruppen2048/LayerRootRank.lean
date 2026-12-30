module

public import Gruppen2048.LayerRootWire

/-! Simultaneous tests of the fourth-layer equations. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Wide Third.Support Orb

set_option maxHeartbeats 800000

variable {d e h n : ℕ} {s : Family d e} {ts : Fin n → Sample} {q : Vec d → Vec e}

structure Masks (e : ℕ) (d : ℕ := 3) where
  xs : Fin d → ℕ
  ws : List ℕ
  one : ℕ
  two : ℕ
  ds : Fin e → Fin e → ℕ

structure Masks.Valid (m : Masks e d) (ts : Fin n → Sample) (q : Vec d → Vec e) : Prop where
  len : m.ws.length = e
  x : ∀ t i, unpack n (m.xs i) t = unpack d (ts t).2.1 i
  w : ∀ t (i : Fin e), unpack n m.ws[i.val]! t = unpack e (ts t).2.2 i
  one : ∀ t, unpack n m.one t = if (ts t).1 = 1 then 1 else 0
  two : ∀ t, unpack n m.two t = if (ts t).1 = 0 ∨ (ts t).1 = 1 then 0 else 1
  ds : ∀ t i j, unpack n (m.ds i j) t =
    let v := unpack d (ts t).2.1
    let w := unpack e (ts t).2.2
    if (ts t).1 = 0 then w i * w j else if (ts t).1 = 1 then 0 else q v i * w j

variable {m : Masks e d} {w : Wire} {A : Datum d e h}

def Masks.vector (m : Masks e d) (ss : List ℕ) (j : ℕ) := applyBits m.ws (row ss j)

theorem Masks.Valid.vector_eq (hm : m.Valid ts q) {ss : List ℕ} {S : Vec e →ₗ[F] Vec h}
    (hs : Table1 S ss) (j : Fin h) (t : Fin n) :
    unpack n (m.vector ss j.val) t = S (unpack e (ts t).2.2) j := by
  rw [Masks.vector,unpack_applyBits hm.len,Finset.sum_apply]
  have hv := congrFun (congrArg S (vec_units (unpack e (ts t).2.2))) j
  rw [map_sum,Finset.sum_apply] at hv
  refine Eq.trans ?_ hv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,hm.w,row_bit hs.len,map_smul,Pi.smul_apply,hs.eq,smul_eq_mul,smul_eq_mul,
    mul_comm]
  rfl

def Masks.act (m : Masks e d) (w : Wire) (j : ℕ) :=
  let v (i : Fin d) := m.xs i &&& m.vector w.act[i.val]! j
  applyBits (List.ofFn v) (pack (fun _ => true) (List.range d))

theorem Masks.Valid.act_eq (hm : m.Valid ts q) (hw : w.Fits A.S A.B) (j : Fin h) (t : Fin n) :
    unpack n (m.act w j.val) t = A.B (unpack d (ts t).2.1) (unpack e (ts t).2.2) j := by
  let x := unpack d (ts t).2.1
  let y := unpack e (ts t).2.2
  have hb : (∑ i : Fin d, x i * A.B (unit i) y j) = A.B x y j := by
    conv_rhs => rw [← vec_units x,map_sum,LinearMap.sum_apply,Finset.sum_apply]
    simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  let v (i : Fin d) := m.xs i &&& m.vector w.act[i.val]! j.val
  change unpack n (applyBits (List.ofFn v) _) t = _
  rw [unpack_applyBits (List.length_ofFn (f := v)),Finset.sum_apply,← hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val < (List.range d).length := by simp
  have he : unpack d (pack (fun _ => true) (List.range d)) i = 1 := by
    rw [unpack,pack_bit _ hi]
    rfl
  have hv : (List.ofFn v)[i.val]! = v i := by
    rw [getElem!_pos _ _ (by simp),List.getElem_ofFn]
  rw [he,one_smul,hv]
  simp only [v,unpack_land,hm.x,hm.vector_eq (hw.act.right i)]
  rfl

def Masks.slice (m : Masks e d) (w : Wire) (i : Fin h) :=
  let b := m.act w i.val
  let c := (m.one &&& m.vector w.sq i.val) ^^^ (m.two &&& b)
  ((m.one ^^^ m.two) &&& b) :: List.ofFn (fun j => m.xs j &&& c)

def Masks.columns (m : Masks e d) (h : ℕ) (w : Wire) :=
  (List.ofFn (fun i => List.ofFn (m.ds i))).flatten ++
  (List.ofFn (fun i : Fin h => m.slice w i)).flatten

theorem Masks.Valid.image (hm : m.Valid ts q) (hw : w.Fits A.S A.B)
    (z : ℕ) (hz : z ∈ m.columns h w) :
    ∃ a, tests A q ts a = unpack n z := by
  simp only [Masks.columns,List.mem_append,List.mem_flatten,List.mem_ofFn] at hz
  rcases hz with (⟨_,⟨i,rfl⟩,hz⟩ | ⟨_,⟨i,rfl⟩,hz⟩)
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    refine ⟨sampleUnit (.inr (i,j)),funext fun t => ?_⟩
    rw [hm.ds]
    let v := unpack d (ts t).2.1
    let y := unpack e (ts t).2.2
    change (if (ts t).1 = 0 then y i * y j else if (ts t).1 = 1 then (0 : F) + 0
      else q v i * y j + (0 + 0)) = _
    simp only [add_zero]
    rfl
  · simp only [Masks.slice,List.mem_cons,List.mem_ofFn] at hz
    rcases hz with rfl | ⟨j,rfl⟩
    · refine ⟨sampleUnit (.inl (none,i)),funext fun t => ?_⟩
      let v := unpack d (ts t).2.1
      let y := unpack e (ts t).2.2
      change (if (ts t).1 = 0 then 0 else if (ts t).1 = 1 then 0 + A.B v y i
        else 0 + (A.B v y i + 0)) = _
      simp only [unpack_land,unpack_xor,Pi.add_apply,hm.one,hm.two,hm.act_eq hw]
      by_cases h0 : (ts t).1 = 0
      · simp [h0]
      by_cases h1 : (ts t).1 = 1 <;> simp [h0,h1,v,y]
    · refine ⟨sampleUnit (.inl (some j,i)),funext fun t => ?_⟩
      let v := unpack d (ts t).2.1
      let y := unpack e (ts t).2.2
      change (if (ts t).1 = 0 then 0 else if (ts t).1 = 1 then v j * A.S y i + 0
        else 0 + (0 + v j * A.B v y i)) = _
      simp only [unpack_land,unpack_xor,Pi.add_apply,hm.one,hm.two,hm.act_eq hw,
        hm.vector_eq hw.sq,hm.x]
      by_cases h0 : (ts t).1 = 0
      · simp [h0]
      by_cases h1 : (ts t).1 = 1 <;> simp [h0,h1,v,y]

private theorem bound {W : Type} [AddCommMonoid W] [Module F W] [Module.Finite F W]
    (U : Submodule F W) (L : W →ₗ[F] Vec n) (hle : U ≤ LinearMap.ker L)
    (ws : List ℕ) (hi : ∀ z ∈ ws, ∃ u, L u = unpack n z) :
    Module.finrank F U + boundedRank n ws ≤ Module.finrank F W := by
  let _ := Module.addCommMonoidToAddCommGroup F (M := W)
  have he : Submodule.span F (Pairing.values n ws) ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact hi z hz
  rw [boundedRank_eq,add_comm]
  exact (Nat.add_le_add (Submodule.finrank_mono he) (Submodule.finrank_mono hle)).trans_eq
    (LinearMap.finrank_range_add_finrank_ker L)

theorem rank (hm : m.Valid ts q) (hw : w.Fits A.S A.B)
    (hq : ∀ x, quad A.s x = q x) {k : ℕ}
    (hr : h + d*h + e*e ≤ k + boundedRank n (m.columns h w)) :
    Module.finrank F (allowed A) ≤ k := by
  have hh := bound (allowed A) (tests A q ts) (allowed_le_ker A q hq ts) (m.columns h w)
    (hm.image hw)
  rw [ambient_dim] at hh
  exact Nat.le_of_add_le_add_right (hh.trans hr)

#print axioms rank

end Gruppen2048.Binary.Fourth.Layer.Root
