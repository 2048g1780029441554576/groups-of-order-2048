module

public import Gruppen2048.CubicSolve
public import Gruppen2048.CubicUnpack

/-! Die Dimension des Lösungsraums als Rang einer Liste gepackter Wörter.
Die Bedingung ist linear in y. Es genügen daher alle x und die
Einheitsvektoren y. Jede Unbekannte liefert ein Wort, das eine Bitstelle je
Gleichung trägt und linear von der Zeile der quadratischen Form abhängt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {d e m : ℕ}

/-- Die Gleichungen: Bitmuster von x und Nummer des Einheitsvektors y. -/
def solvePoints (d : ℕ) : List (ℕ × ℕ) :=
  (List.range d).flatMap fun j => (List.range (2^d)).map fun x => (x,j)

/-- Beitrag des Monoms p in der Gleichung t. Ohne Index gehört die Unbekannte
zur Quadratabbildung, mit Index i zur Wirkung des i-ten Einheitsvektors. -/
def solveBit (c : Option ℕ) (p t : ℕ × ℕ) : Bool :=
  let q := (t.1.testBit p.1 && p.2 == t.2) ^^ (p.1 == t.2 && t.1.testBit p.2)
  match c with
  | none => q
  | some i => (t.1.testBit i && q) ^^ (i == t.2 && (t.1.testBit p.1 && t.1.testBit p.2))

/-- Die nur von d abhängige Tafel der gepackten Monombeiträge. -/
def solveTable (d : ℕ) (ps : Places) : List (List ℕ) :=
  (none :: (List.range d).map some).map fun c =>
    ps.map fun p => pack (solveBit c p) (solvePoints d)

/-- Die Wörter aller Unbekannten zu den Zeilen `rs`. -/
def solveWords (tb : List (List ℕ)) (rs : List ℕ) : List ℕ :=
  tb.flatMap fun t => rs.map fun r => applyBits t r

/-- Die Dimension des Lösungsraums als Kernelrechnung. -/
def solveDim (d : ℕ) (tb : List (List ℕ)) (rs : List ℕ) : ℕ :=
  rs.length + d * rs.length - bitRank (solveWords tb rs)

/-- Die Wörter `rs` sind die Zeilen der Familie in der Reihenfolge der Plätze. -/
def SolveRows {ps : Places} (hp : GoodPlaces d m ps) (s : Family d e) (rs : List ℕ) : Prop :=
  rs.length = e ∧ ∀ (k : Fin e) (p : Fin m), unpack m rs[k.val]! p = s.val k (placesEquiv hp p)

/-- Die Unbekannte als skalares Paar. -/
def solveUnit (c : Option (Fin d)) (k : Fin e) : Scalars d e :=
  let l : Vec e →ₗ[F] Vec 1 := LinearMap.pi fun _ => LinearMap.proj k
  match c with
  | none => (l,0)
  | some i => (0,(LinearMap.proj i : Vec d →ₗ[F] F).smulRight l)

theorem solveUnit_span : Submodule.span F
    (Set.range fun z : Option (Fin d) × Fin e => solveUnit z.1 z.2) = ⊤ := by
  refine top_unique fun p _ => ?_
  have hp : p = (∑ k, p.1 (unit k) 0 • solveUnit none k) +
      ∑ i, ∑ k, p.2 (unit i) (unit k) 0 • solveUnit (some i) k := by
    have ext1 (l : Vec e →ₗ[F] Vec 1) (w : Vec e) :
        l w 0 = ∑ k, l (unit k) 0 * w k := by
      conv_lhs => rw [← vec_units w,map_sum]
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
    refine Prod.ext ?_ ?_
    · refine LinearMap.ext fun w => funext fun j => ?_
      rw [Subsingleton.elim j 0,ext1]
      simp only [Prod.fst_add,Prod.fst_sum,Prod.smul_fst,LinearMap.add_apply,LinearMap.sum_apply,
        Pi.add_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply]
      simp only [solveUnit,LinearMap.zero_apply,Pi.zero_apply,Finset.sum_const_zero,
        mul_zero,add_zero,LinearMap.pi_apply,LinearMap.proj_apply,smul_eq_mul]
    · refine LinearMap.ext fun x => LinearMap.ext fun w => funext fun j => ?_
      rw [Subsingleton.elim j 0]
      conv_lhs => rw [← vec_units x,map_sum]
      rw [LinearMap.sum_apply,Finset.sum_apply]
      simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply,Prod.snd_add,Prod.snd_sum,
        Prod.smul_snd,LinearMap.add_apply,LinearMap.sum_apply,Pi.add_apply,Finset.sum_apply]
      simp only [solveUnit,LinearMap.zero_apply,Pi.zero_apply,Finset.sum_const_zero,
        mul_zero,zero_add,LinearMap.smulRight_apply,LinearMap.smul_apply,Pi.smul_apply,
        LinearMap.pi_apply,LinearMap.proj_apply,smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ext1 (p.2 (unit i)) w,Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  rw [hp]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
    (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span ⟨(none,k),rfl⟩
  · exact Submodule.subset_span ⟨(some i,k),rfl⟩

/-- Die linke Seite der Bedingung an einer Stelle als lineare Form. -/
def solveAt (s : Family d e) (x y : Vec d) : Scalars d e →ₗ[F] F where
  toFun p := (p.1 (cross s x y + cross s y x) +
    (p.2 x (cross s x y + cross s y x) + p.2 y (quad s x))) 0
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply,Pi.add_apply]
    ring
  map_smul' c p := by
    simp only [Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,Pi.smul_apply,Pi.add_apply,
      smul_eq_mul,RingHom.id_apply]
    ring

theorem solveAt_add (s : Family d e) (x y z : Vec d) (p : Scalars d e) :
    solveAt s x (y+z) p = solveAt s x y p + solveAt s x z p := by
  change (p.1 (cross s x (y+z) + cross s (y+z) x) +
    (p.2 x (cross s x (y+z) + cross s (y+z) x) + p.2 (y+z) (quad s x))) 0 =
    (p.1 (cross s x y + cross s y x) +
      (p.2 x (cross s x y + cross s y x) + p.2 y (quad s x))) 0 +
    (p.1 (cross s x z + cross s z x) +
      (p.2 x (cross s x z + cross s z x) + p.2 z (quad s x))) 0
  simp only [cross_split_left,cross_split_right,map_add,LinearMap.add_apply,Pi.add_apply]
  ring

/-- Es genügt, die Einheitsvektoren für y einzusetzen. -/
theorem mem_solve_iff (s : Family d e) (p : Scalars d e) :
    p ∈ solveSpace s ↔ ∀ (x : Vec d) (j : Fin d), solveAt s x (unit j) p = 0 := by
  constructor
  · intro hp x j
    exact congrFun (hp x (unit j)) 0
  · intro hp x y
    funext i
    rw [Subsingleton.elim i 0]
    let f : Vec d →+ F := {
      toFun := fun y => solveAt s x y p
      map_zero' := by
        have hh := solveAt_add s x 0 0 p
        rw [add_zero] at hh
        exact left_eq_add.mp hh
      map_add' := fun y z => solveAt_add s x y z p }
    change f y = 0
    rw [← vec_units y,map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases scalar_cases (y j) with h | h
    · rw [h,zero_smul,map_zero]
    · rw [h,one_smul]
      exact hp x j

/-- Alle Gleichungen zusammen. -/
def solveAll (s : Family d e) : Scalars d e →ₗ[F] Vec (solvePoints d).length :=
  LinearMap.pi fun t => ∑ j : Fin d, if j.val = (solvePoints d)[t.val]!.2 then
    solveAt s (unpack d (solvePoints d)[t.val]!.1) (unit j) else 0

theorem solvePoints_mem (x j : ℕ) : (x,j) ∈ solvePoints d ↔ x < 2^d ∧ j < d := by
  simp only [solvePoints,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,hj,_,hx,rfl,rfl⟩
    exact ⟨hx,hj⟩
  · rintro ⟨hx,hj⟩
    exact ⟨j,hj,x,hx,rfl,rfl⟩

theorem solvePoints_get (t : Fin (solvePoints d).length) :
    ∃ (x : ℕ) (j : Fin d), (solvePoints d)[t.val]! = (x,j.val) := by
  have hm : (solvePoints d)[t.val]! ∈ solvePoints d := by
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem t.isLt]
    exact List.getElem_mem _
  obtain ⟨_,hj⟩ := (solvePoints_mem _ _).mp hm
  exact ⟨_,⟨_,hj⟩,rfl⟩

theorem solveAll_apply (s : Family d e) (p : Scalars d e) (t : Fin (solvePoints d).length)
    {x : ℕ} {j : Fin d} (ht : (solvePoints d)[t.val]! = (x,j.val)) :
    solveAll s p t = solveAt s (unpack d x) (unit j) p := by
  change (∑ i : Fin d, if i.val = (solvePoints d)[t.val]!.2 then
    solveAt s (unpack d (solvePoints d)[t.val]!.1) (unit i) else 0) p = _
  rw [ht,Fintype.sum_eq_single j,ite_eq_left rfl]
  intro i hi
  exact ite_eq_right fun h => hi (Fin.ext h)

theorem solveAll_ker (s : Family d e) : LinearMap.ker (solveAll s) = solveSpace s := by
  ext p
  rw [LinearMap.mem_ker,mem_solve_iff]
  constructor
  · intro hp x j
    obtain ⟨u,rfl⟩ := (unpack_bijective d).2 x
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp
      ((solvePoints_mem (d := d) u.val j.val).mpr ⟨u.isLt,j.isLt⟩)
    have hh := congrFun hp ⟨i,hi⟩
    rw [solveAll_apply s p ⟨i,hi⟩ (x := u.val) (j := j) (by
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
      exact he)] at hh
    exact hh
  · intro hp
    funext t
    obtain ⟨x,j,ht⟩ := solvePoints_get t
    rw [solveAll_apply s p t ht]
    exact hp _ _

/-- Ein Bit als Skalar. -/
def bitField (b : Bool) : F := if b then 1 else 0

theorem bitField_xor (p q : Bool) : bitField (p ^^ q) = bitField p + bitField q := by
  cases p <;> cases q <;> decide

theorem bitField_and (p q : Bool) : bitField (p && q) = bitField p * bitField q := by
  cases p <;> cases q <;> decide

/-- Der Monombeitrag ist der Koeffizient der Zeile in der Gleichung. -/
theorem solveAt_unit (s : Family d e) (x : ℕ) (j : Fin d) (c : Option (Fin d)) (k : Fin e) :
    solveAt s (unpack d x) (unit j) (solveUnit c k) =
      ∑ p : Pair d, s.val k p *
        bitField (solveBit (c.map Fin.val) (p.val.1.val,p.val.2.val) (x,j.val)) := by
  have hc (y z : Vec d) : cross s y z k = ∑ p : Pair d, s.val k p * (y p.val.1 * z p.val.2) := by
    rw [cross,Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Pi.smul_apply,smul_eq_mul,mul_comm]
    rfl
  have hu (i : Fin d) : (unit j : Vec d) i = bitField (i.val == j.val) := by
    by_cases h : j = i
    · subst h
      simp [unit,bitField]
    · have hv : ¬ i.val = j.val := fun he => h (Fin.ext he.symm)
      simp [unit,bitField,h,hv]
  have hx (i : Fin d) : unpack d x i = bitField (x.testBit i.val) := rfl
  cases c with
  | none =>
    change (cross s (unpack d x) (unit j) + cross s (unit j) (unpack d x)) k + (0+0) = _
    rw [Pi.add_apply,hc,hc,add_zero,add_zero,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [solveBit,Option.map_none,bitField_xor,bitField_and,hu,hx]
    ring
  | some i =>
    change (0 : F) + (unpack d x i *
        (cross s (unpack d x) (unit j) + cross s (unit j) (unpack d x)) k +
      (unit j : Vec d) i * cross s (unpack d x) (unpack d x) k) = _
    rw [Pi.add_apply,hc,hc,hc,zero_add,← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [solveBit,Option.map_some,bitField_xor,bitField_and,hu,hx]
    ring

/-- Ein Wort der Liste ist die Bildspalte der zugehörigen Unbekannten. -/
theorem solveWord_eq {ps : Places} (hp : GoodPlaces d m ps) {s : Family d e} {rs : List ℕ}
    (hr : SolveRows hp s rs) (c : Option (Fin d)) (k : Fin e) :
    unpack (solvePoints d).length (applyBits (ps.map fun p =>
        pack (solveBit (c.map Fin.val) p) (solvePoints d)) rs[k.val]!) =
      solveAll s (solveUnit c k) := by
  rw [unpack_applyBits (n := m) (by rw [List.length_map,hp.1])]
  funext t
  obtain ⟨x,j,ht⟩ := solvePoints_get t
  rw [solveAll_apply s _ t ht,solveAt_unit,Finset.sum_apply,← (placesEquiv hp).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,hr.2 k p,map_bang _ (hp.1.symm ▸ p.isLt),places_get hp p,
    unpack,pack_bit _ t.isLt,ht]
  rfl

/-- Hauptsatz der Rechnung: Der Rang der Wörter bestimmt die Dimension. -/
theorem solve_finrank_dim {ps : Places} (hp : GoodPlaces d m ps) {s : Family d e} {rs : List ℕ}
    (hr : SolveRows hp s rs) :
    Module.finrank F (solveSpace s) = solveDim d (solveTable d ps) rs := by
  have hmem (x : ℕ) : x ∈ solveWords (solveTable d ps) rs ↔
      ∃ (c : Option (Fin d)) (k : Fin e), applyBits (ps.map fun p =>
        pack (solveBit (c.map Fin.val) p) (solvePoints d)) rs[k.val]! = x := by
    have hk (t : List ℕ) : x ∈ rs.map (fun r => applyBits t r) ↔
        ∃ k : Fin e, applyBits t rs[k.val]! = x := by
      rw [List.mem_map]
      constructor
      · rintro ⟨r,hrs,rfl⟩
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hrs
        refine ⟨⟨i,hr.1 ▸ hi⟩,?_⟩
        rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
        rfl
      · rintro ⟨k,rfl⟩
        have hi : k.val < rs.length := hr.1.symm ▸ k.isLt
        refine ⟨rs[k.val]!,?_,rfl⟩
        rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
        exact List.getElem_mem hi
    simp only [solveWords,solveTable,List.mem_flatMap,List.mem_map,List.mem_cons,List.mem_range]
    constructor
    · rintro ⟨_,⟨c,hc,rfl⟩,hx⟩
      obtain ⟨k,hx⟩ := (hk _).mp (List.mem_map.mpr hx)
      rcases hc with rfl | ⟨i,hi,rfl⟩
      · exact ⟨none,k,hx⟩
      · exact ⟨some ⟨i,hi⟩,k,hx⟩
    · rintro ⟨c,k,hx⟩
      refine ⟨_,⟨c.map Fin.val,?_,rfl⟩,List.mem_map.mp ((hk _).mpr ⟨k,hx⟩)⟩
      cases c with
      | none => exact Or.inl rfl
      | some i => exact Or.inr ⟨i.val,i.isLt,rfl⟩
  have hb : ∀ x ∈ solveWords (solveTable d ps) rs, x < 2 ^ (solvePoints d).length := by
    intro x hx
    obtain ⟨c,k,rfl⟩ := (hmem x).mp hx
    apply applyBits_lt
    intro y hy
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hy
    exact pack_bound _ _
  have hs : {v | v ∈ (solveWords (solveTable d ps) rs).map (unpack (solvePoints d).length)} =
      solveAll s '' Set.range fun z : Option (Fin d) × Fin e => solveUnit z.1 z.2 := by
    ext v
    change v ∈ (solveWords (solveTable d ps) rs).map (unpack (solvePoints d).length) ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨c,k,rfl⟩ := (hmem x).mp hx
      exact ⟨_,⟨(c,k),rfl⟩,(solveWord_eq hp hr c k).symm⟩
    · rintro ⟨_,⟨⟨c,k⟩,rfl⟩,rfl⟩
      exact ⟨_,(hmem _).mpr ⟨c,k,rfl⟩,solveWord_eq hp hr c k⟩
  have hd : Module.finrank F (Scalars d e) = e + d*e := by
    rw [Module.finrank_prod,Module.finrank_linearMap,Module.finrank_linearMap,
      Module.finrank_linearMap]
    simp
  have hh : Module.finrank F (LinearMap.range (solveAll s)) +
      Module.finrank F (LinearMap.ker (solveAll s)) = Module.finrank F (Scalars d e) :=
    @LinearMap.finrank_range_add_finrank_ker F (Scalars d e) _ _ _ Prod.instAddCommGroup _ _ _ _ _ (solveAll s)
  rw [solveDim,hr.1,bitRank_eq _ _ hb,hs,Submodule.span_image,solveUnit_span,Submodule.map_top,
    ← solveAll_ker,← hd,← hh,Nat.add_sub_cancel_left]

end Gruppen2048.Binary.Third.Pairing
