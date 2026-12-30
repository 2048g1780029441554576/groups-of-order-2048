module

public import Gruppen2048.CubicMomentOrbit
public import Gruppen2048.CubicSolveRank
public import Gruppen2048.CubicBlockBits
public import Gruppen2048.CubicDeltaWords

/-! Ein System für die Zeilen als Rang gepackter Wörter. Matrizen mit h
Zeilen und e Spalten sind Zahlen mit dem Bit i + e·a für den Eintrag (a,i). -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment

open Pairing

variable {d e h m : ℕ}

/-- Matrizen als Bitvektoren. -/
def decode (h e : ℕ) : Vec (h*e) ≃ₗ[F] Mats e h where
  toFun v :=
    { toFun := fun w a => ∑ i, v (finProdFinEquiv (a,i)) * w i
      map_add' := fun w z => funext fun a => by
        simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := fun c w => funext fun a => by
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  map_add' v w := by
    refine LinearMap.ext fun z => funext fun a => ?_
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,Pi.add_apply,add_mul,
      Finset.sum_add_distrib]
  map_smul' c v := by
    refine LinearMap.ext fun z => funext fun a => ?_
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  invFun S := fun k => S (unit (finProdFinEquiv.symm k).2) (finProdFinEquiv.symm k).1
  left_inv v := by
    funext k
    obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective k
    simp [unit]
  right_inv S := by
    refine LinearMap.ext fun w => funext fun a => ?_
    simp only [Equiv.symm_apply_apply,LinearMap.coe_mk,AddHom.coe_mk]
    conv_rhs => rw [← vec_units w,map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem decode_unit (v : Vec (h*e)) (a : Fin h) (i : Fin e) :
    decode h e v (unit i) a = v (finProdFinEquiv (a,i)) := by
  change ∑ k, v (finProdFinEquiv (a,k)) * (unit i : Vec e) k = _
  simp [unit]

/-- Die Quadratabbildung zu einer Zahl. -/
def squareOf (h e sg : ℕ) : Mats e h := decode h e (unpack (h*e) sg)

/-- Die Wirkung mit den Bildern `ws` der ersten Einheitsvektoren. -/
def actionOf (d h e : ℕ) (ws : List ℕ) : ActionData d e h :=
  ∑ c : Fin d, (LinearMap.proj c : Vec d →ₗ[F] F).smulRight (squareOf h e ws[c.val]!)

theorem squareOf_unit (sg : ℕ) (a : Fin h) (i : Fin e) :
    squareOf h e sg (unit i) a = bitField (sg.testBit (i.val+e*a.val)) := by
  rw [squareOf,decode_unit,unpack,finProdFinEquiv_apply_val]
  rfl

theorem actionOf_apply (ws : List ℕ) (x : Vec d) :
    actionOf d h e ws x = ∑ c, x c • squareOf h e ws[c.val]! := by
  rw [actionOf,LinearMap.sum_apply]
  rfl

theorem actionOf_unit (ws : List ℕ) (x : Vec d) (a : Fin h) (i : Fin e) :
    actionOf d h e ws x (unit i) a =
      ∑ c, x c * bitField (ws[c.val]!.testBit (i.val+e*a.val)) := by
  rw [actionOf_apply,LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearMap.smul_apply,Pi.smul_apply,squareOf_unit,smul_eq_mul]

/-- Die linke Seite der kubischen Bedingung. -/
def eqn (p : Pairs d e h) (c : Rows d e) (x y : Vec d) : Vec h :=
  p.1 (bil c x y + bil c y x) + (p.2 x (bil c x y + bil c y x) + p.2 y (diag c x))

theorem bil_add_rows (a b : Rows d e) (x y : Vec d) :
    bil (a+b) x y = bil a x y + bil b x y := by
  simp only [bil,Pi.add_apply,smul_add,Finset.sum_add_distrib]

theorem bil_smul_rows (t : F) (a : Rows d e) (x y : Vec d) :
    bil (t • a) x y = t • bil a x y := by
  simp only [bil,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => smul_comm _ _ _

theorem eqn_add (p : Pairs d e h) (a b : Rows d e) (x y : Vec d) :
    eqn p (a+b) x y = eqn p a x y + eqn p b x y := by
  simp only [eqn,diag,bil_add_rows,map_add]
  abel

theorem eqn_smul (p : Pairs d e h) (t : F) (a : Rows d e) (x y : Vec d) :
    eqn p (t • a) x y = t • eqn p a x y := by
  simp only [eqn,diag,bil_smul_rows,← smul_add,map_smul]

theorem bil_left_add (c : Rows d e) (x y z : Vec d) :
    bil c (x+y) z = bil c x z + bil c y z := by
  simp only [bil,Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib]

theorem bil_right_add (c : Rows d e) (x y z : Vec d) :
    bil c x (y+z) = bil c x y + bil c x z := by
  simp only [bil,Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib]

theorem eqn_right (p : Pairs d e h) (c : Rows d e) (x y z : Vec d) :
    eqn p c x (y+z) = eqn p c x y + eqn p c x z := by
  simp only [eqn,bil_left_add,bil_right_add,map_add,LinearMap.add_apply]
  abel

theorem sat_units (p : Pairs d e h) (c : Rows d e) :
    Sat c p ↔ ∀ (x : Vec d) (j : Fin d), eqn p c x (unit j) = 0 := by
  constructor
  · intro hc x j
    exact hc x (unit j)
  · intro hc x y
    change eqn p c x y = 0
    let g : Vec d →+ Vec h := {
      toFun := eqn p c x
      map_zero' := by
        have hh := eqn_right p c x 0 0
        rw [add_zero] at hh
        exact left_eq_add.mp hh
      map_add' := eqn_right p c x }
    change g y = 0
    rw [← vec_units y,map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases scalar_cases (y j) with hj | hj
    · rw [hj,zero_smul,map_zero]
    · rw [hj,one_smul]
      exact hc x j

/-- Alle Gleichungen, blockweise nach der letzten Koordinate. -/
def allEqn (p : Pairs d e h) : Rows d e →ₗ[F] Vec (h*(solvePoints d).length) where
  toFun c := fun t =>
    let q := (solvePoints d)[(finProdFinEquiv.symm t).2.val]!
    eqn p c (unpack d q.1) (unpack d (2^q.2)) (finProdFinEquiv.symm t).1
  map_add' a b := by
    funext t
    exact congrFun (eqn_add p a b _ _) _
  map_smul' k a := by
    funext t
    exact congrFun (eqn_smul p k a _ _) _

theorem allEqn_apply (p : Pairs d e h) (c : Rows d e) (a : Fin h)
    (z : Fin (solvePoints d).length) :
    allEqn p c (finProdFinEquiv (a,z)) =
      eqn p c (unpack d (solvePoints d)[z.val]!.1) (unpack d (2^(solvePoints d)[z.val]!.2)) a := by
  change eqn p c (unpack d (solvePoints d)[(finProdFinEquiv.symm (finProdFinEquiv (a,z))).2.val]!.1)
    (unpack d (2^(solvePoints d)[(finProdFinEquiv.symm (finProdFinEquiv (a,z))).2.val]!.2))
    (finProdFinEquiv.symm (finProdFinEquiv (a,z))).1 = _
  rw [Equiv.symm_apply_apply]

theorem allEqn_ker (p : Pairs d e h) (c : Rows d e) :
    c ∈ LinearMap.ker (allEqn p) ↔ Sat c p := by
  rw [LinearMap.mem_ker,sat_units]
  constructor
  · intro hc x j
    obtain ⟨u,rfl⟩ := (unpack_bijective d).2 x
    obtain ⟨z,hz,he⟩ := List.mem_iff_getElem.mp
      ((solvePoints_mem (d := d) u.val j.val).mpr ⟨u.isLt,j.isLt⟩)
    funext a
    have hh := congrFun hc (finProdFinEquiv (a,⟨z,hz⟩))
    rw [allEqn_apply] at hh
    have hg : (solvePoints d)[z]! = (u.val,j.val) := by
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hz]
      exact he
    simp only [hg,deltaWords_unpack_pow] at hh
    exact hh
  · intro hc
    funext t
    obtain ⟨⟨a,z⟩,rfl⟩ := finProdFinEquiv.surjective t
    obtain ⟨x,j,hz⟩ := solvePoints_get z
    rw [allEqn_apply,hz,deltaWords_unpack_pow,hc]
    rfl

/-- Der Einheitskoeffizient. -/
def atom (p : Pair d) (i : Fin e) : Rows d e := fun r => if r = p then unit i else 0

theorem atom_span : Submodule.span F
    (Set.range fun z : Pair d × Fin e => atom z.1 z.2) = ⊤ := by
  refine top_unique fun c _ => ?_
  have hc : c = ∑ p, ∑ i, c p i • atom p i := by
    funext r
    rw [Finset.sum_apply,Fintype.sum_eq_single r]
    · conv_lhs => rw [← vec_units (c r)]
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by simp [atom]
    · intro p hp
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by simp [atom,hp.symm]
  rw [hc]
  exact Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(p,i),rfl⟩)

theorem bil_atom (p : Pair d) (i : Fin e) (x y : Vec d) :
    bil (atom p i) x y = (x p.val.1 * y p.val.2) • unit i := by
  rw [bil,Fintype.sum_eq_single p]
  · simp [atom]
  · intro r hr
    simp [atom,hr]

/-- Tafelwort zum Monom p und zur Spalte c. -/
def partWord (d : ℕ) (p : ℕ × ℕ) : ℕ → ℕ
  | 0 => pack (solveBit none p) (solvePoints d)
  | c+1 => pack (solveBit (some c) p) (solvePoints d)

/-- Tafel für h Blöcke, nur von d und h abhängig. -/
def wideTable (d h : ℕ) (ps : Places) : List (List ℕ) :=
  ps.map fun p => (List.range (h*(d+1))).map fun k =>
    partWord d p (k % (d+1)) <<< ((k / (d+1)) * (solvePoints d).length)

/-- Koeffizienten der Spalte i in allen Blöcken. -/
def rowCode (d h e : ℕ) (vs : List ℕ) (i : ℕ) : ℕ :=
  pack (fun k => vs[k % (d+1)]!.testBit (i + e*(k / (d+1)))) (List.range (h*(d+1)))

def momentWords (d h e : ℕ) (tt : List (List ℕ)) (vs : List ℕ) : List ℕ :=
  (List.range e).flatMap fun i =>
    let u := rowCode d h e vs i
    tt.map fun t => applyBits t u

theorem partWord_bit (p : ℕ × ℕ) (c : ℕ) (z : Fin (solvePoints d).length) :
    unpack (solvePoints d).length (partWord d p c) z =
      bitField (solveBit (match c with | 0 => none | c+1 => some c) p (solvePoints d)[z.val]!) := by
  cases c <;> exact congrArg bitField (pack_bit _ z.isLt)

theorem partWord_bound (p : ℕ × ℕ) (c : ℕ) :
    partWord d p c < 2^(solvePoints d).length := by
  cases c <;> exact pack_bound _ _

/-- Ein Wort als Bildspalte eines Einheitskoeffizienten. -/
theorem word_eq (sg : ℕ) (ws : List ℕ) (p : Pair d) (i : Fin e) :
    unpack (h*(solvePoints d).length)
        (applyBits ((List.range (h*(d+1))).map fun k =>
          partWord d (p.val.1.val,p.val.2.val) (k % (d+1)) <<<
            ((k / (d+1)) * (solvePoints d).length)) (rowCode d h e (sg::ws) i.val)) =
      allEqn (squareOf h e sg,actionOf d h e ws) (atom p i) := by
  rw [unpack_applyBits (n := h*(d+1)) (by rw [List.length_map,List.length_range])]
  funext t
  obtain ⟨⟨a,z⟩,rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨x,j,hz⟩ := solvePoints_get z
  rw [Finset.sum_apply,← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  have hterm (b : Fin h) (c : Fin (d+1)) :
      (unpack (h*(d+1)) (rowCode d h e (sg::ws) i.val) (finProdFinEquiv (b,c)) •
        unpack (h*(solvePoints d).length) ((List.range (h*(d+1))).map fun k =>
          partWord d (p.val.1.val,p.val.2.val) (k % (d+1)) <<<
            ((k / (d+1)) * (solvePoints d).length))[(finProdFinEquiv (b,c)).val]!)
        (finProdFinEquiv (a,z)) =
      if b = a then bitField ((sg::ws)[c.val]!.testBit (i.val+e*b.val)) *
        unpack (solvePoints d).length (partWord d (p.val.1.val,p.val.2.val) c.val) z else 0 := by
    have hk := (finProdFinEquiv (b,c)).isLt
    have h1 : (finProdFinEquiv (b,c)).val % (d+1) = c.val := by
      rw [finProdFinEquiv_apply_val]
      simp only [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt c.isLt
    have h2 : (finProdFinEquiv (b,c)).val / (d+1) = b.val := by
      rw [finProdFinEquiv_apply_val,Nat.add_mul_div_left _ _ (Nat.succ_pos d),
        Nat.div_eq_of_lt c.isLt,zero_add]
    have hr : (List.range (h*(d+1)))[(finProdFinEquiv (b,c)).val]! = (finProdFinEquiv (b,c)).val := by
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem (by rwa [List.length_range])]
      simp
    have hu : unpack (h*(d+1)) (rowCode d h e (sg::ws) i.val) (finProdFinEquiv (b,c)) =
        bitField ((sg::ws)[c.val]!.testBit (i.val+e*b.val)) := by
      rw [unpack,rowCode,pack_bit _ (by rwa [List.length_range]),hr,h1,h2]
      rfl
    rw [Pi.smul_apply,smul_eq_mul,hu,map_bang _ (by rwa [List.length_range]),hr,h1,h2,
      shift_block (partWord_bound _ _)]
    split <;> simp
  simp only [hterm]
  rw [Fintype.sum_eq_single a (fun b hb => Finset.sum_eq_zero fun c _ => ite_eq_right hb)]
  simp only [ite_true]
  rw [Fin.sum_univ_succ,allEqn_apply,hz]
  simp only [partWord_bit,hz,deltaWords_unpack_pow,Fin.val_zero,Fin.val_succ,
    List.getElem!_cons_zero,List.getElem!_cons_succ]
  have hu (k : Fin d) : (unit j : Vec d) k = bitField (k.val == j.val) := by
    by_cases hk : j = k
    · subst hk
      simp [unit,bitField]
    · have hv : ¬ k.val = j.val := fun he => hk (Fin.ext he.symm)
      simp [unit,bitField,hk,hv]
  have hx (k : Fin d) : unpack d x k = bitField (x.testBit k.val) := rfl
  simp only [eqn,diag,bil_atom,← add_smul,map_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,squareOf_unit,actionOf_unit,solveBit,bitField_xor,bitField_and,hu,hx]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun c _ => by ring

/-- Hauptsatz für ein einzelnes System. -/
theorem rowCount_rank {ps : Places} (hp : GoodPlaces d m ps) (sg : ℕ) (ws : List ℕ) :
    rowCount (squareOf h e sg) (actionOf d h e ws) =
      2^(m*e - bitRank (momentWords d h e (wideTable d h ps) (sg::ws))) := by
  let g := allEqn (squareOf h e sg,actionOf d h e ws)
  have hmem (x : ℕ) : x ∈ momentWords d h e (wideTable d h ps) (sg::ws) ↔
      ∃ (p : Pair d) (i : Fin e), applyBits ((List.range (h*(d+1))).map fun k =>
          partWord d (p.val.1.val,p.val.2.val) (k % (d+1)) <<<
            ((k / (d+1)) * (solvePoints d).length)) (rowCode d h e (sg::ws) i.val) = x := by
    simp only [momentWords,wideTable,List.mem_flatMap,List.mem_range,List.mem_map]
    constructor
    · rintro ⟨i,hi,_,⟨q,hq,rfl⟩,rfl⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hq
      have hg := places_get hp ⟨k,hp.1 ▸ hk⟩
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hk] at hg
      change ps[k] = _ at hg
      refine ⟨placesEquiv hp ⟨k,hp.1 ▸ hk⟩,⟨i,hi⟩,?_⟩
      rw [hg]
    · rintro ⟨p,i,rfl⟩
      obtain ⟨k,rfl⟩ := (placesEquiv hp).surjective p
      refine ⟨i.val,i.isLt,_,⟨ps[k.val]!,?_,rfl⟩,?_⟩
      · rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem (hp.1.symm ▸ k.isLt)]
        exact List.getElem_mem _
      · rw [places_get hp k]
  have hb : ∀ x ∈ momentWords d h e (wideTable d h ps) (sg::ws),
      x < 2^(h*(solvePoints d).length) := by
    intro x hx
    obtain ⟨p,i,rfl⟩ := (hmem x).mp hx
    apply applyBits_lt
    intro y hy
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
    have hk' : k / (d+1) < h := Nat.div_lt_of_lt_mul (by
      rw [mul_comm]
      exact List.mem_range.mp hk)
    rw [Nat.shiftLeft_eq]
    calc
      _ < 2^(solvePoints d).length * 2^((k/(d+1))*(solvePoints d).length) :=
        Nat.mul_lt_mul_of_pos_right (partWord_bound _ _) (Nat.two_pow_pos _)
      _ = 2^((k/(d+1)+1)*(solvePoints d).length) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hk')
  have hs : {v | v ∈ (momentWords d h e (wideTable d h ps) (sg::ws)).map
      (unpack (h*(solvePoints d).length))} =
      g '' Set.range fun z : Pair d × Fin e => atom z.1 z.2 := by
    ext v
    change v ∈ (momentWords d h e (wideTable d h ps) (sg::ws)).map
      (unpack (h*(solvePoints d).length)) ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨p,i,rfl⟩ := (hmem x).mp hx
      exact ⟨_,⟨(p,i),rfl⟩,(word_eq sg ws p i).symm⟩
    · rintro ⟨_,⟨⟨p,i⟩,rfl⟩,rfl⟩
      exact ⟨_,(hmem _).mpr ⟨p,i,rfl⟩,word_eq sg ws p i⟩
  have hd : Module.finrank F (Rows d e) = m*e := by
    rw [Module.finrank_pi_fintype]
    simp [hp.2.2.2]
  have hh := g.finrank_range_add_finrank_ker
  have hr : rowCount (squareOf h e sg) (actionOf d h e ws) = Nat.card (LinearMap.ker g) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun c => (allEqn_ker _ c).symm)
  rw [hr,Module.natCard_eq_pow_finrank (K := F),Nat.card_zmod,bitRank_eq _ _ hb,hs,
    Submodule.span_image,atom_span,Submodule.map_top,← hd,← hh,Nat.add_sub_cancel_left]

end Gruppen2048.Binary.Third.Moment
