module

public import Gruppen2048.LayerBigSetup

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

variable {d e t : ℕ} {u : Masks e d} {cs : List (List ℕ)} {s : Family d e}
   {ts : Fin t → Sample} {zbits : ℕ}

def productAt (u : Masks e d) (cs : List (List ℕ)) (j : ℕ) :=
  let v (i : Fin d) := u.xs i &&& applyBits (List.ofFn u.xs) (row cs[i.val]! j)
  applyBits (List.ofFn v) (pack (fun _ => true) (List.range d))

theorem product_eq (hu : InputsOk u ts) (hc : Table2 (crossMap s) cs) (a : Fin t) (j : Fin e) :
    unpack t (productAt u cs j.val) a = quad s (unpack d (ts a).2.1) j := by
  let x := unpack d (ts a).2.1
  let B := crossMap s
  have hx (i : Fin d) : unpack t (List.ofFn u.xs)[i.val]! a = x i := by
    rw [getElem!_pos _ _ (by simp),List.getElem_ofFn]
    exact hu.2.1 a i
  have he (i : Fin d) :
      unpack t (applyBits (List.ofFn u.xs) (row cs[i.val]! j.val)) a = B (unit i) x j := by
    rw [unpack_applyBits (List.length_ofFn (f := u.xs)),Finset.sum_apply]
    have hv := congrFun (congrArg (B (unit i)) (vec_units x)) j
    rw [map_sum,Finset.sum_apply] at hv
    refine Eq.trans ?_ hv
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := hc.right i
    rw [Pi.smul_apply,hx,row_bit h.len,map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
    exact congrArg (x k * ·) (congrFun (h.eq k).symm j)
  have hb : (∑ i : Fin d, x i * B (unit i) x j) = B x x j := by
    have hv := congrArg (fun w => B w x j) (vec_units x)
    simpa only [map_sum,LinearMap.sum_apply,Finset.sum_apply,map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul] using hv
  let v (i : Fin d) := u.xs i &&& applyBits (List.ofFn u.xs) (row cs[i.val]! j.val)
  change unpack t (applyBits (List.ofFn v) _) a = B x x j
  rw [unpack_applyBits (List.length_ofFn (f := v)),Finset.sum_apply,← hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val < (List.range d).length := by simp
  have ho : unpack d (pack (fun _ => true) (List.range d)) i = 1 := by
    rw [unpack,pack_bit _ hi]
    rfl
  have hv : (List.ofFn v)[i.val]! = v i := by
    rw [getElem!_pos _ _ (by simp),List.getElem_ofFn]
  rw [ho,one_smul,hv]
  simp only [v,unpack_land,hu.2.1,he]
  rfl

abbrev ZeroOk (zbits : ℕ) (ts : Fin t → Sample) :=
  ∀ a, unpack t zbits a = if (ts a).1 = 0 then 1 else 0

def replaceDs (u : Masks e d) (zbits : ℕ) (cs : List (List ℕ)) : Masks e d :=
  {u with ds := fun i j =>
    ((zbits &&& u.ws[i.val]!) ^^^ (u.two &&& productAt u cs i.val)) &&& u.ws[j.val]!}

theorem output_ok (hu : InputsOk u ts) (hz : ZeroOk zbits ts) (hc : Table2 (crossMap s) cs) :
    OutputsOk (replaceDs u zbits cs) ts cs := by
  intro a i j
  simp only [replaceDs,unpack_land,unpack_xor,Pi.add_apply,hu.2.2.1,hu.2.2.2.2,hz,
    product_eq hu hc,hc.apply,crossMap_apply,quad]
  by_cases h0 : (ts a).1 = 0
  · simp [h0]
  by_cases h1 : (ts a).1 = 1
  · simp [h0,h1]
  · simp [h0,h1]

variable {r n m : ℕ} {ps : Places}

def automatic (x : Alignment) (cs : List (List ℕ)) (M : List PQ) (l : Rays)
    (u : Masks e (r+n)) (zbits : ℕ) (ts : Fin t → Sample) : Setup r n e t :=
  ⟨x,cs,M,l,ts,replaceDs u zbits cs⟩

abbrev FastOk (z : Setup r n e t) (m : ℕ) (ps : Places) :=
  z.x.Ok (r+n) m e ps ∧ shapeOk (r+n) (r+n) z.cs = true ∧
  crossOk (r+n) m ps z.x.rs z.cs = true ∧ upperOk r m ps z.x.rs = true ∧
  z.M.all (good (r+n) e z.cs) = true ∧ z.M.all (shortOk r n) = true ∧
  (z.M.map Prod.fst).Nodup ∧ z.x.src.2.2 ≤ z.M.length * (frames n n * 2^(r*n))

theorem autoSetup (hp : GoodPlaces (r+n) m ps)
    {x : Alignment} {cs : List (List ℕ)} {M : List PQ} {l : Rays}
    {u : Masks e (r+n)} (hu : InputsOk u ts) (hz : ZeroOk zbits ts)
    (h : FastOk (automatic (r := r) (n := n) x cs M l u zbits ts) m ps) :
    (automatic (r := r) (n := n) x cs M l u zbits ts).Ok m ps := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := h
  have cr := cross_ok hp (x.rows hp ha) hb hc
  exact ⟨ha,hb,hc,hd,he,hf,hg,hh,hu,output_ok hu hz cr⟩

#print axioms autoSetup

end Gruppen2048.Binary.Fourth.Layer.Big
