module

public import Gruppen2048.CubicSupportOrbit
public import Gruppen2048.CubicWideTargets
public import Gruppen2048.CubicWitnessMain

/-! A chart describes a quotient of the universal last layer by its rows
and a right inverse. The masks of the row spaces certify the enumeration. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Charts

open Pairing Support Moment

variable {d e k h : ℕ} {s : Family d e}

structure Chart where
  rows : List ℕ
  cols : List ℕ
  back : List ℕ

namespace Chart

variable (p : Chart)

def ok (k h : ℕ) : Bool :=
  Nat.beq p.rows.length h && p.rows.all (fun w => Nat.blt w (2^k)) &&
  Nat.beq (bitRank p.rows) h && Witness.sameList p.cols (transpose k p.rows) &&
  Nat.beq p.back.length h && Witness.sameList (comp p.cols p.back) (units h)

def proj (k h : ℕ) : Vec k →ₗ[F] Vec h := LinearMap.pi fun i => Support.form k p.rows[i.val]!

structure Good (k h : ℕ) : Prop where
  len : p.rows.length = h
  bound : ∀ x ∈ p.rows, x < 2^k
  rank : bitRank p.rows = h
  table : Table1 (p.proj k h) p.cols
  small : ∀ x ∈ p.cols, x < 2^h
  inv : p.back.length = h
  right : ∀ j : Fin h, p.proj k h (unpack k p.back[j.val]!) = unit j

theorem good (hp : p.ok k h = true) : p.Good k h := by
  simp only [ok,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true,Nat.blt_eq] at hp
  obtain ⟨⟨⟨⟨⟨hl,hb⟩,hr⟩,hc⟩,ht⟩,hi⟩ := hp
  have hc' := Witness.sameList_eq hc
  have tab : Table1 (p.proj k h) p.cols := by
    refine ⟨by simp [hc',transpose],fun i => ?_⟩
    rw [hc',transpose,map_bang _ (by simp),show (List.range k)[i.val]! = i.val by simp]
    funext j
    rw [row_bit hl]
    exact formMap_unit (unpack k p.rows[j.val]!) i
  refine ⟨hl,hb,hr,tab,?_,ht,?_⟩
  · intro x hx
    rw [hc',transpose] at hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact (pack_bound _ p.rows).trans_eq (by rw [hl])
  · intro j
    have hu := (units_ok h).2.2 j
    rw [← Witness.sameList_eq hi,comp,map_bang _ (lt_of_lt_of_eq j.isLt ht.symm),tab.apply] at hu
    exact hu.symm

variable {p}

theorem Good.onto (hp : p.Good k h) : Function.Surjective (p.proj k h) := by
  intro v
  refine ⟨∑ j, v j • unpack k p.back[j.val]!,?_⟩
  rw [map_sum]
  simp only [map_smul,hp.right,vec_units]

variable (T : Universal s k)

def action (p : Chart) (h : ℕ) : ActionData d e h where
  toFun x := (p.proj k h).comp (T.B x)
  map_add' x y := by rw [map_add,LinearMap.comp_add]
  map_smul' c x := by rw [map_smul,LinearMap.comp_smul,RingHom.id_apply]

theorem compat (p : Chart) (h : ℕ) :
    Compatible s ((p.proj k h).comp T.S) (p.action T h) := by
  intro x y
  have hh := congrArg (p.proj k h) (T.ok x y)
  rw [(p.proj k h).map_add,(p.proj k h).map_add,map_zero] at hh
  exact hh

theorem full (hp : p.Good k h) : Full ((p.proj k h).comp T.S) (p.action T h) := by
  rw [full_iff_solve,injective_iff_map_eq_zero]
  intro f hf
  have hz : f.comp (p.proj k h) = 0 :=
    (injective_iff_map_eq_zero _).mp ((full_iff_solve T.S T.B).mp T.full) _ hf
  refine LinearMap.ext fun v => ?_
  obtain ⟨x,rfl⟩ := hp.onto v
  exact LinearMap.congr_fun hz x

def pairAt (hp : p.Good k h) : SolvePairs s h :=
  ⟨((p.proj k h).comp T.S,p.action T h),p.compat T h,full T hp⟩

noncomputable def model (hp : p.Good k h) : Datum d e h := ofPair (pairAt T hp)

theorem range_eq (hp : p.Good k h) :
    solveRange (pairAt T hp) = (spanOf k p.rows).map T.codes.toLinearMap := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [spanOf,Submodule.map_span,Submodule.span_le]
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    refine ⟨LinearMap.proj (⟨i,lt_of_lt_of_eq hi hp.len⟩ : Fin h),?_⟩
    change _ = vec T.codes p.rows[i]
    rw [T.codes_eq,← getElem!_pos p.rows i hi]
    rfl
  · rw [LinearEquiv.finrank_map_eq,spanOf_finrank hp.bound,hp.rank,solveRange_finrank]

end Chart

def complete (k h : ℕ) (L : List Chart) : Bool :=
  Nat.ble h k && L.all (fun p => p.ok k h) && ascending (L.map fun p => mask p.rows) &&
    Nat.beq L.length (framesCalc k h / framesCalc h h)

variable (T : Universal s k) {L : List Chart}

theorem score_sum (hc : complete k h L = true) (P : parent s) (f : Chart → ℕ)
    (hf : ∀ p ∈ L, ∀ hp : p.Good k h, score (Chart.model T hp) P.val = f p) :
    parentScore h P = (L.map f).sum := by
  classical
  simp only [complete,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Nat.beq_eq,framesCalc_eq] at hc
  obtain ⟨⟨⟨hh,hg⟩,ha⟩,hl⟩ := hc
  have good (i : Fin L.length) := Chart.good _ (hg _ (List.get_mem L i))
  let a : Fin L.length → Planes s h := fun i =>
    ⟨solveRange (Chart.pairAt T (good i)),solveRange_finrank _⟩
  have hb : Function.Bijective a := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · intro i j hij
      have he := congrArg Subtype.val hij
      change solveRange (Chart.pairAt T (good i)) = solveRange (Chart.pairAt T (good j)) at he
      rw [Chart.range_eq,Chart.range_eq] at he
      have he' : spanOf k (L.get i).rows = spanOf k (L.get j).rows :=
        (Submodule.orderIsoMapComap T.codes).injective he
      have hn := ascending_nodup ha
      have hi : i.val < (L.map fun p => mask p.rows).length := by rw [List.length_map]; exact i.isLt
      have hj : j.val < (L.map fun p => mask p.rows).length := by rw [List.length_map]; exact j.isLt
      refine Fin.ext ((hn.getElem_inj_iff (hi := hi) (hj := hj)).mp ?_)
      rw [List.getElem_map,List.getElem_map]
      exact mask_eq (good i).bound (good j).bound he'
    · rw [Nat.card_fin,planes_card _ _ (by rw [T.dim]; exact hh),T.dim,hl]
  let := Fintype.ofFinite (Planes s h)
  let E := Equiv.ofBijective a hb
  rw [parentScore,← E.sum_comp,← Fin.sum_univ_getElem]
  refine Fintype.sum_equiv (finCongr (List.length_map f).symm) _ _ fun i => ?_
  rw [List.getElem_map]
  exact (score_pair (a i) (Chart.pairAt T (good i)) rfl P.val).trans
    (hf _ (List.get_mem L i) (good i))

#print axioms score_sum

end Gruppen2048.Binary.Third.Wide.Charts
