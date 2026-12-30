module

public import Gruppen2048.CubicMomentRank

/-! Eine im Kernel prüfbare Liste aller Unterräume. Verschiedenheit folgt
aus aufsteigenden Bitmasken, Vollständigkeit aus der Gaußzahl. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment

open Pairing Gruppen2048.Binary.Third.Interval

variable {d e h m n : ℕ}

def spanOf (n : ℕ) (ws : List ℕ) : Submodule F (Vec n) :=
  Submodule.span F {v | v ∈ ws.map (unpack n)}

/-- Die Menge aller Linearkombinationen als Zahl. -/
def mask (ws : List ℕ) : ℕ :=
  (List.range (2^ws.length)).foldr (fun r b => 2^(applyBits ws r) ||| b) 0

theorem mask_bit (ws : List ℕ) (x : ℕ) :
    (mask ws).testBit x = true ↔ ∃ r < 2^ws.length, applyBits ws r = x := by
  have key (l : List ℕ) : (l.foldr (fun r b => 2^(applyBits ws r) ||| b) 0).testBit x = true ↔
      ∃ r ∈ l, applyBits ws r = x := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_two_pow]
      simp
  rw [mask,key]
  simp only [List.mem_range]

theorem mem_spanOf (ws : List ℕ) (v : Vec n) :
    v ∈ spanOf n ws ↔ ∃ r < 2^ws.length, unpack n (applyBits ws r) = v := by
  have hv : {v | v ∈ ws.map (unpack n)} =
      Set.range fun k : Fin ws.length => unpack n ws[k.val]! := by
    ext v
    change v ∈ ws.map (unpack n) ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
      refine ⟨⟨i,hi⟩,?_⟩
      change unpack n ws[i]! = _
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
      rfl
    · rintro ⟨k,rfl⟩
      refine ⟨ws[k.val]!,?_,rfl⟩
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem k.isLt]
      exact List.getElem_mem _
  rw [spanOf,hv,Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,rfl⟩
    obtain ⟨u,rfl⟩ := (unpack_bijective ws.length).2 c
    exact ⟨u.val,u.isLt,unpack_applyBits rfl _⟩
  · rintro ⟨r,_,rfl⟩
    exact ⟨unpack ws.length r,(unpack_applyBits rfl _).symm⟩

theorem mask_eq {us ws : List ℕ} (hu : ∀ x ∈ us, x < 2^n) (hw : ∀ x ∈ ws, x < 2^n)
    (he : spanOf n us = spanOf n ws) : mask us = mask ws := by
  have key {us ws : List ℕ} (hu : ∀ x ∈ us, x < 2^n) (hw : ∀ x ∈ ws, x < 2^n)
      (he : spanOf n us = spanOf n ws) (x : ℕ) (hx : (mask us).testBit x = true) :
      (mask ws).testBit x = true := by
    obtain ⟨r,hr,rfl⟩ := (mask_bit us x).mp hx
    have hm := (mem_spanOf (n := n) us _).mpr ⟨r,hr,rfl⟩
    rw [he] at hm
    obtain ⟨k,hk,hh⟩ := (mem_spanOf ws _).mp hm
    exact (mask_bit ws _).mpr ⟨k,hk,unpack_inj (applyBits_lt hw k) (applyBits_lt hu r) hh⟩
  apply Nat.eq_of_testBit_eq
  intro x
  exact Bool.eq_iff_iff.mpr ⟨key hu hw he x,key hw hu he.symm x⟩

def framesCalc (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => framesCalc n k * (2^n - 2^k)

theorem framesCalc_eq (n k : ℕ) : framesCalc n k = frames n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [framesCalc,ih,frames,frames,Finset.prod_range_succ]

/-- Anzahl aller Unterräume von 𝔽₂ⁿ. -/
def gaussTotal (n : ℕ) : ℕ :=
  ((List.range (n+1)).map fun i => framesCalc n i / framesCalc i i).sum

theorem spaces_count (n : ℕ) : Nat.card (Submodule F (Vec n)) = gaussTotal n := by
  let dim : Submodule F (Vec n) → Fin (n+1) := fun E =>
    ⟨Module.finrank F E,Nat.lt_succ_of_le (E.finrank_le.trans_eq (finrank_vec_frames n))⟩
  have hc (i : Fin (n+1)) : Nat.card {E // dim E = i} = framesCalc n i.val / framesCalc i.val i.val := by
    have hh := planes_id (V := Vec n) i.val
      ((Nat.le_of_lt_succ i.isLt).trans_eq (finrank_vec_frames n).symm)
    rw [finrank_vec_frames] at hh
    rw [framesCalc_eq,framesCalc_eq,← hh]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun E =>
      ⟨fun h => ⟨stable_id E,congrArg Fin.val h⟩,fun h => Fin.ext h.2⟩)
  rw [card_total_fibers dim,gaussTotal,← sum_range_list]
  simp only [hc]
  exact Fin.sum_univ_eq_sum_range (fun i => framesCalc n i / framesCalc i i) (n+1)

/-- Streng aufsteigende Zahlenliste. -/
def ascending : List ℕ → Bool
  | [] => true
  | [_] => true
  | x::y::l => Nat.blt x y && ascending (y::l)

theorem ascending_nodup : ∀ {l : List ℕ}, ascending l = true → l.Nodup := by
  have key : ∀ (l : List ℕ) (x : ℕ), ascending (x::l) = true → ∀ y ∈ l, x < y := by
    intro l
    induction l with
    | nil => simp
    | cons z l ih =>
      intro x hx y hy
      rw [ascending,Bool.and_eq_true,Nat.blt_eq] at hx
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx.1
      · exact hx.1.trans (ih z hx.2 y hy)
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro hx
    refine List.nodup_cons.mpr ⟨fun hm => (key l x hx x hm).false,ih ?_⟩
    cases l with
    | nil => rfl
    | cons y l =>
      rw [ascending,Bool.and_eq_true] at hx
      exact hx.2

/-- Prüfung einer vollständigen Liste von Basen aller Unterräume. -/
def goodSpaces (n : ℕ) (L : List (List ℕ)) : Bool :=
  L.all (fun ws => ws.all (fun x => Nat.blt x (2^n)) && Nat.beq (bitRank ws) ws.length) &&
    ascending (L.map mask) && Nat.beq L.length (gaussTotal n)

theorem goodSpaces_mem {L : List (List ℕ)} (hL : goodSpaces n L = true) {ws : List ℕ}
    (hw : ws ∈ L) : (∀ x ∈ ws, x < 2^n) ∧ bitRank ws = ws.length := by
  rw [goodSpaces,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true] at hL
  have hh := hL.1.1 ws hw
  rw [Bool.and_eq_true,List.all_eq_true,Nat.beq_eq] at hh
  exact ⟨fun x hx => Nat.blt_eq.mp (hh.1 x hx),hh.2⟩

theorem goodSpaces_bijective {L : List (List ℕ)} (hL : goodSpaces n L = true) :
    Function.Bijective fun i : Fin L.length => spanOf n L[i] := by
  have hg := hL
  rw [goodSpaces,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq] at hg
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro i j hij
    have hm := mask_eq (goodSpaces_mem hL (List.getElem_mem i.isLt)).1
      (goodSpaces_mem hL (List.getElem_mem j.isLt)).1 hij
    have hn := ascending_nodup hg.1.2
    have hi : i.val < (L.map mask).length := by rw [List.length_map]; exact i.isLt
    have hj : j.val < (L.map mask).length := by rw [List.length_map]; exact j.isLt
    refine Fin.ext ((hn.getElem_inj_iff (hi := hi) (hj := hj)).mp ?_)
    rw [List.getElem_map,List.getElem_map]
    exact hm
  · rw [Nat.card_fin,spaces_count]
    exact hg.2

theorem spanOf_finrank {ws : List ℕ} (hw : ∀ x ∈ ws, x < 2^n) :
    Module.finrank F (spanOf n ws) = bitRank ws := (bitRank_eq n ws hw).symm

theorem actionOf_range {ws : List ℕ} (hw : ws.length ≤ d) :
    LinearMap.range (actionOf d h e ws) = (spanOf (h*e) ws).map (decode h e).toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [actionOf_apply]
    refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
    refine ⟨unpack (h*e) ws[c.val]!,?_,rfl⟩
    by_cases hc : c.val < ws.length
    · refine Submodule.subset_span (List.mem_map.mpr ⟨_,?_,rfl⟩)
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hc]
      exact List.getElem_mem hc
    · rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_lt hc)]
      change unpack (h*e) 0 ∈ _
      rw [unpack_zero]
      exact Submodule.zero_mem _
  · rw [spanOf,Submodule.map_span,Submodule.span_le]
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    refine ⟨unit ⟨i,hi.trans_le hw⟩,?_⟩
    rw [actionOf_apply,Fintype.sum_eq_single ⟨i,hi.trans_le hw⟩]
    · change (if _ then (1 : F) else 0) • squareOf h e ws[i]! = _
      rw [ite_eq_left rfl,one_smul,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
      rfl
    · intro c hc
      change (if _ then (1 : F) else 0) • _ = _
      rw [ite_eq_right hc.symm,zero_smul]

/-- Die Wirkungssumme als Summe über die Liste. -/
theorem actionSum_list {L : List (List ℕ)} (hL : goodSpaces (h*e) L = true) (S : Mats e h) :
    actionSum d S =
      (L.map fun ws => frames d ws.length * rowCount S (actionOf d h e ws)).sum := by
  classical
  let : Fintype (Submodule F (Mats e h)) := Fintype.ofFinite _
  let D := Submodule.orderIsoMapComap (decode h e)
  let a : Fin L.length ≃ Submodule F (Mats e h) :=
    (Equiv.ofBijective _ (goodSpaces_bijective hL)).trans D.toEquiv
  have ha (i : Fin L.length) : a i = (spanOf (h*e) (L.get i)).map (decode h e).toLinearMap := rfl
  have hd (i : Fin L.length) : Module.finrank F (a i) = (L.get i).length := by
    have hg := goodSpaces_mem hL (List.get_mem L i)
    rw [ha,LinearEquiv.finrank_map_eq]
    exact (spanOf_finrank hg.1).trans hg.2
  rw [actionSum_spaces S (fun W => actionOf d h e (L.get (a.symm W))) (by
    intro W hW
    obtain ⟨i,rfl⟩ := a.surjective W
    rw [a.symm_apply_apply,ha]
    exact actionOf_range (by rw [← hd]; exact hW)),finsum_eq_sum_of_fintype,← a.sum_comp]
  simp only [hd,a.symm_apply_apply]
  rw [← Fin.sum_univ_getElem]
  simp only [List.getElem_map]
  exact Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i => by simp

/-- Spalten einer Matrix als Zahlen. -/
def columnCodes (h e sg : ℕ) : List ℕ :=
  (List.range e).map fun i => pack (fun a => sg.testBit (i+e*a)) (List.range h)

theorem squareOf_rank (h e sg : ℕ) :
    Module.finrank F (LinearMap.range (squareOf h e sg)) = bitRank (columnCodes h e sg) := by
  have hc (i : Fin e) : squareOf h e sg (unit i) =
      unpack h (pack (fun a => sg.testBit (i.val+e*a)) (List.range h)) := by
    funext a
    rw [squareOf_unit,unpack,pack_bit _ (by rw [List.length_range]; exact a.isLt)]
    have hr : (List.range h)[a.val]! = a.val := by
      rw [List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_range]; exact a.isLt)]
      simp
    rw [hr]
    rfl
  rw [bitRank_eq h _ (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact (pack_bound _ _).trans_eq (by rw [List.length_range]))]
  have he : LinearMap.range (squareOf h e sg) =
      Submodule.span F {v | v ∈ (columnCodes h e sg).map (unpack h)} := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [← vec_units x,map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul,hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_map.mpr
        ⟨_,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩,rfl⟩))
    · rw [Submodule.span_le]
      rintro v hv
      obtain ⟨_,hx,rfl⟩ := List.mem_map.mp hv
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact ⟨unit ⟨i,List.mem_range.mp hi⟩,hc _⟩
  rw [he]

/-- Kernelrechnung für eine Quadratabbildung und eine Teilliste. -/
def systemSum (d m h e : ℕ) (tt : List (List ℕ)) (sg : ℕ) (L : List (List ℕ)) : ℕ :=
  (L.map fun ws => framesCalc d ws.length *
    2^(m*e - bitRank (momentWords d h e tt (sg::ws)))).sum

theorem systemSum_append (d m h e : ℕ) (tt : List (List ℕ)) (sg : ℕ) (L K : List (List ℕ)) :
    systemSum d m h e tt sg (L++K) = systemSum d m h e tt sg L + systemSum d m h e tt sg K := by
  rw [systemSum,List.map_append,List.sum_append]
  rfl

theorem actionSum_calc {ps : Places} (hp : GoodPlaces d m ps) {L : List (List ℕ)}
    (hL : goodSpaces (h*e) L = true) (sg : ℕ) :
    actionSum d (squareOf h e sg) = systemSum d m h e (wideTable d h ps) sg L := by
  rw [actionSum_list hL,systemSum]
  simp only [rowCount_rank hp,framesCalc_eq]

/-- Die Gesamtzahl als endliche Kernelrechnung mit h+1 Quadratabbildungen. -/
theorem total_calc {ps : Places} (hp : GoodPlaces d m ps) {L : List (List ℕ)}
    (hL : goodSpaces (h*e) L = true) (sg : ℕ → ℕ)
    (hs : ∀ r ≤ h, r ≤ e → bitRank (columnCodes h e (sg r)) = r) :
    total d e h = ∑ r ∈ Finset.range (h+1),
      rankCount e h r * systemSum d m h e (wideTable d h ps) (sg r) L := by
  rw [total_ranks d e h (fun r => squareOf h e (sg r))
    fun r hr he => (squareOf_rank h e (sg r)).trans (hs r hr he)]
  simp only [actionSum_calc hp hL]

end Gruppen2048.Binary.Third.Moment
