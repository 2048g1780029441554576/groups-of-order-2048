module

public import Gruppen2048.CubicSupportCode

/-! Vorgeschriebene Werte einer Quadrattafel und die Prüfung eines
Basiswechsels an den Vektoren vom Gewicht höchstens zwei. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Layers Layers.Model Pairing Wide

variable {d e k m : ℕ}

theorem bil_unit (a : Pair d → Vec k) (i j : Fin d) :
    bil a (unit i) (unit j) = if h : i ≤ j then a ⟨(i,j),h⟩ else 0 := by
  unfold bil
  split
  · next h =>
    rw [Finset.sum_eq_single (⟨(i,j),h⟩ : Pair d)]
    · simp [unit]
    · rintro ⟨⟨x,y⟩,hxy⟩ _ hn
      have : ¬ (i = x ∧ j = y) := fun hh => hn (Subtype.ext (Prod.ext hh.1.symm hh.2.symm))
      by_cases h1 : i = x
      · have h2 : ¬ j = y := fun h2 => this ⟨h1,h2⟩
        simp [unit,h2]
      · simp [unit,h1]
    · simp
  · next h =>
    refine Finset.sum_eq_zero ?_
    rintro ⟨⟨x,y⟩,hxy⟩ _
    by_cases h1 : i = x
    · have h2 : ¬ j = y := fun h2 => h (h1 ▸ h2 ▸ hxy)
      simp [unit,h2]
    · simp [unit,h1]

theorem diag_unit (a : Pair d → Vec k) (i : Fin d) : diag a (unit i) = a ⟨(i,i),le_rfl⟩ := by
  rw [diag,bil_unit,dite_eq_left le_rfl]

theorem diag_two (a : Pair d → Vec k) (x y : Vec d) :
    diag a (x+y) = diag a x + diag a y + (bil a x y + bil a y x) := by
  rw [← pol_diag,pol]; abel

/-- Eine quadratische Abbildung verschwindet, wenn sie es auf allen Vektoren
vom Gewicht höchstens zwei tut. -/
theorem diag_small (a : Pair d → Vec k) (h1 : ∀ i, diag a (unit i) = 0)
    (h2 : ∀ i j : Fin d, j < i → diag a (unit j + unit i) = 0) (x : Vec d) : diag a x = 0 := by
  have ha : a = 0 := by
    funext ⟨⟨i,j⟩,hij⟩
    change i ≤ j at hij
    rcases hij.eq_or_lt with rfl | hl
    · exact (diag_unit a i).symm.trans (h1 i)
    · have hh := h2 j i hl
      rw [diag_two,h1,h1,bil_unit,bil_unit,dite_eq_left hl.le,dite_eq_right (not_le.mpr hl),
        zero_add,zero_add,add_zero] at hh
      exact hh
  rw [ha]; simp [diag,bil]

section Prescribe

variable {s : Family d e} {S : Vec e →ₗ[F] Vec k} {B : ActionData d e k} {D : Codes}

theorem swapOf_proj {r : Vec d → Carrier S} (hr : ∀ x, (standardLayers S).proj (r x) = cross s x x)
    (x y : Vec d) : (standardLayers S).proj (swapOf (standardLayers S) s B r x y) =
      cross s x y + cross s y x := by
  rw [swapOf,map_add,map_sub,map_add,hr,hr,hr,(standardLayers S).proj_inc,cross_add_left,
    cross_add_right,cross_add_right,add_zero]
  have h2 (a : Vec e) : -a = a := neg_eq_of_add_eq_zero_left (twice a)
  simp only [sub_eq_add_neg,neg_add,h2]
  have h1 := twice (cross s x x)
  have h3 := twice (cross s y y)
  calc _ = (cross s x x + cross s x x) + (cross s y y + cross s y y) +
      (cross s x y + cross s y x) := by abel
    _ = _ := by rw [h1,h3,add_zero,zero_add]

theorem prescribe (hc : Compatible s S B) (h1 : Table2 (crossMap s) D.cs) (h2 : Table1 S D.ss)
    (h3 : Table2 B D.bs) : ∃ t, ∃ u : (standardLayers S).Law B t, Over u s ∧
      Matches s S B (fun x => t x x) D := by
  let L := standardLayers S
  obtain ⟨t,u,hu⟩ := (over_iff L s B).mpr hc
  have hr := law_squares u hu
  have ex (p : ℕ × ℕ) (w : Carrier S) (hw : unpack e p.1 = L.proj w) :
      ∃ z, L.inc z = pr S p - w := by
    apply (L.exact _).mp
    rw [map_sub,← hw]
    exact sub_self _
  have cc (i j : Fin d) : unpack e (D.c i j) = cross s (unit i) (unit j) := (h1.eq i j).symm
  have ea (i : Fin d) := ex (D.c i i,D.dl[i.val]!) (t (unit i) (unit i))
    ((cc i i).trans (hu _ _).symm)
  have eb (j i : Fin d) := ex (D.eps j i) (swapOf L s B (fun x => t x x) (unit j) (unit i)) (by
    rw [swapOf_proj (fun x => hu x x)]
    change unpack e (D.c j i ^^^ D.c i j) = _
    rw [unpack_xor,cc,cc])
  choose α hα using ea
  choose β hβ using eb
  let a : Pair d → Vec k := fun p => if p.val.1 = p.val.2 then α p.val.1 else β p.val.1 p.val.2
  have hd (x : Vec d) : L.shifted t a x x = t x x + L.inc (diag a x) := shifted_diag L t a x
  refine ⟨_,shifted_law u a,shifted_over hu a,
    ⟨law_squares (shifted_law u a) (shifted_over hu a),h1,h2,h3,?_,?_⟩⟩
  · intro i
    change L.shifted t a (unit i) (unit i) = _
    rw [hd,diag_unit]
    change _ + L.inc (if i = i then α i else _) = _
    rw [ite_eq_left rfl,hα,add_sub_cancel]
  · intro i j hl
    have hs (x y : Vec d) : swapOf L s B (fun x => L.shifted t a x x) x y =
        swapOf L s B (fun x => t x x) x y + L.inc (bil a x y + bil a y x) := by
      simp only [swapOf,hd]
      rw [diag_two,map_add L.inc (diag a x + diag a y),map_add L.inc (diag a x) (diag a y)]
      rw [← sub_eq_zero]
      have hz := L.inc_twice (bil a x y + bil a y x)
      rw [← neg_eq_zero,← hz]
      abel
    rw [hs,bil_unit,bil_unit,dite_eq_left hl.le,dite_eq_right (not_le.mpr hl),add_zero]
    change _ + L.inc (if j = i then _ else β j i) = _
    rw [ite_eq_right hl.ne,hβ,add_sub_cancel]

end Prescribe

/-! ### Prüfung eines Basiswechsels -/

def phiGo (ss qc fs : List ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | n+1, v => if v.testBit n then cadd ss (phiGo ss qc fs n v) (qc[n]!,fs[n]!)
    else phiGo ss qc fs n v

/-- Daten eines Basiswechsels: Spalten auf den drei Schichten sowie die
Werte der beiden Korrekturen auf Basisvektoren. -/
structure Move where
  pc : List ℕ
  qc : List ℕ
  yc : List ℕ
  ls : List ℕ
  fs : List ℕ

def same (p q : ℕ × ℕ) : Bool := Nat.beq p.1 q.1 && Nat.beq p.2 q.2

theorem same_eq {p q : ℕ × ℕ} (h : same p q = true) : p = q := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  exact Prod.ext (Nat.beq_eq.mp h1) (Nat.beq_eq.mp h2)

namespace Codes

variable (D : Codes)

def point (e : ℕ) (tab : ℕ → ℕ × ℕ) (M : Move) (x px l : ℕ) : Bool :=
  same (cadd D.ss (phiGo D.ss M.qc M.fs e (tab x).1) (0,applyBits M.yc (tab x).2))
    (cadd D.ss (0,applyBits D.ss l ^^^ bil2 D.bs px l) (tab px))

def pointsOk (d e : ℕ) (tab : ℕ → ℕ × ℕ) (M : Move) : Bool :=
  (List.range d).all fun i =>
    D.point e tab M (2^i) M.pc[i]! M.ls[i]! &&
    (List.range i).all fun j =>
      D.point e tab M (2^j ^^^ 2^i) (M.pc[j]! ^^^ M.pc[i]!)
        (M.ls[j]! ^^^ M.ls[i]! ^^^ applyBits M.qc (D.c j i) ^^^ bil2 D.cs M.pc[j]! M.pc[i]!)

end Codes

section Fix

variable {s : Family d e} {S : Vec e →ₗ[F] Vec k} {B : ActionData d e k} {D : Codes}
    {t : Vec d → Vec d → Carrier S}

theorem points_fixer (u : (standardLayers S).Law B t) (hu : Over u s)
    (H : Matches s S B (fun x => t x x) D) (M : Move) (P : First d) (Q : First e) (Y : First k)
    (hP : Encodes P M.pc) (hQ : Encodes Q M.qc) (hY : Encodes Y M.yc)
    (hq : ∀ x, Q (quad s x) = quad s (P x)) (hs : ∀ v, Y (S v) = S (Q v))
    (hb : ∀ x v, Y (B x v) = B (P x) (Q v)) (tab : ℕ → ℕ × ℕ)
    (htab : ∀ x < 2^d, tab x = D.tabGo d x)
    (hok : D.pointsOk d e tab M = true) : P ∈ fixer u s := by
  let L := standardLayers S
  have hgr : Graded u u s s P Q Y := ⟨hq,hs,hb⟩
  obtain ⟨f0,l0,c0⟩ := hgr.comparison
  -- Die lineare Korrektur wird auf den Basisvektoren angepasst.
  let T : Vec d →ₗ[F] Vec e := liftCombine fun i => unpack e M.ls[i.val]! - l0 (unit i)
  have c1 := c0.vary T
  let l : Vec d → Vec e := fun x => l0 x + T x
  have hl (i : Fin d) : l (unit i) = unpack e M.ls[i.val]! := by
    change l0 (unit i) + T (unit i) = _
    have : T (unit i) = unpack e M.ls[i.val]! - l0 (unit i) := by
      rw [Interval.unit_single_id]; exact (liftCombine_single _ _).trans (by
        rw [← Interval.unit_single_id])
    rw [this,add_sub_cancel]
  -- Ebenso die Korrektur des Kerns.
  have hex (j : Fin e) : ∃ z, L.inc z =
      pr S (M.qc[j.val]!,M.fs[j.val]!) - f0 (carrierPair S (unit j) 0) := by
    apply (L.exact _).mp
    rw [map_sub,c0.proj_eq]
    change unpack e M.qc[j.val]! - Q (unit j) = 0
    rw [hQ.2.2,sub_self]
  choose z hz using hex
  obtain ⟨f,fi,fp,hf⟩ := L.kernel_variation L Q Y f0 c0.inc_eq c0.proj_eq (liftCombine z)
  have hfu (j : Fin e) : f (carrierPair S (unit j) 0) = pr S (M.qc[j.val]!,M.fs[j.val]!) := by
    rw [hf]
    change _ + L.inc (liftCombine z (unit j)) = _
    rw [Interval.unit_single_id,liftCombine_single,hz,← Interval.unit_single_id,add_sub_cancel]
  have hphi (n : ℕ) (hn : n ≤ e) (v : ℕ) : pr S (phiGo D.ss M.qc M.fs n v) =
      f (carrierPair S (unpack e (v % 2^n)) 0) := by
    induction n with
    | zero =>
      rw [Nat.pow_zero,Nat.mod_one,unpack_zero]
      exact (pr_zero S).trans (map_zero f).symm
    | succ n ih =>
      have hd : n < e := hn
      rw [unpack_step e n v hd,phiGo]
      split
      · rw [pr_add H.hS,ih hd.le,← hfu ⟨n,hd⟩,← map_add]
        congr 1
        apply carrier_ext
        · rfl
        · change 0 + 0 + S (fun i => unpack e (v % 2^n) i * unit (⟨n,hd⟩ : Fin e) i) = 0
          have : (fun i => unpack e (v % 2^n) i * unit (⟨n,hd⟩ : Fin e) i : Vec e) = 0 := by
            funext i
            by_cases h : (⟨n,hd⟩ : Fin e) = i
            · subst h
              have : (v % 2^n).testBit n = false := by rw [Nat.testBit_mod_two_pow]; simp
              simp [unpack,this]
            · simp [unit,h]
          rw [this,map_zero,add_zero,add_zero]
      · exact ih hd.le
  have c2 : Comparison u u s s P Q Y f l := ⟨hgr,fi,fp,c1.zero,c1.cross_eq⟩
  obtain ⟨p,hp,_⟩ := c2.offset hu hu
  have hval (x : ℕ) (hx : x < 2^d) : t (unpack d x) (unpack d x) = pr S (tab x) := by
    rw [htab x hx,tabGo_ok H d le_rfl,Nat.mod_eq_of_lt hx]
  have hpt (x px w : ℕ) (hx : x < 2^d) (hpx : px < 2^d) (hw : l (unpack d x) = unpack e w)
      (hh : P (unpack d x) = unpack d px) (ho : D.point e tab M x px w = true) :
      diag p (unpack d x) = 0 := by
    have hE := congrArg (pr S) (same_eq ho)
    have hv := hp (unpack d x)
    rw [hh,hw,hval x hx,hval px hpx] at hv
    have h1 : f (pr S (tab x)) =
        pr S (cadd D.ss (phiGo D.ss M.qc M.fs e (tab x).1) (0,applyBits M.yc (tab x).2)) := by
      rw [pr_add H.hS,hphi e le_rfl,pr_inc,hY.apply,← fi,← map_add]
      congr 1
      apply carrier_ext
      · change unpack e (tab x).1 = unpack e ((tab x).1 % 2^e) + 0
        rw [mod_unpacked,add_zero]
      · change unpack k (tab x).2 = 0 + unpack k (tab x).2 + carrierTwist S _ 0
        rw [carrierTwist_zero_right,add_zero,zero_add]
    rw [h1,hE,pr_add H.hS,pr_inc,unpack_xor,H.hS.apply,H.hB.apply] at hv
    apply L.inj
    rw [map_zero]
    exact right_eq_add.mp hv
  have hpb (i : Fin d) : M.pc[i.val]! < 2^d := by
    have hi := lt_of_lt_of_eq i.isLt hP.1.symm
    rw [getElem!_pos M.pc i.val hi]
    exact hP.2.1 _ (List.getElem_mem hi)
  have hun (i : Fin d) : unpack d (2^i.val) = unit i := deltaWords_unpack_pow i
  have hpl (i : Fin d) : 2^i.val < 2^d := Nat.pow_lt_pow_right (by decide) i.isLt
  have hall (i : Fin d) := List.all_eq_true.mp hok i.val (List.mem_range.mpr i.isLt)
  have hzero := diag_small p
    (fun i => by
      rw [← hun i]
      refine hpt _ _ _ (hpl i) (hpb i) ?_ ?_ (Bool.and_eq_true_iff.mp (hall i)).1
      · rw [hun,hl]
      · rw [hun,hP.2.2])
    (fun i j hj => by
      have ho := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hall i)).2 j.val
        (List.mem_range.mpr hj)
      rw [← hun i,← hun j,← unpack_xor]
      refine hpt _ _ _ (Nat.xor_lt_two_pow (hpl j) (hpl i))
        (Nat.xor_lt_two_pow (hpb j) (hpb i)) ?_ ?_ ho
      · have hc := c2.cross_eq (unit j) (unit i)
        rw [unpack_xor,hun,hun,unpack_xor,unpack_xor,unpack_xor,H.cross.apply,crossMap_apply,
          hQ.apply,c_ok H,← hP.2.2,← hP.2.2,← hl,← hl]
        rw [← eq_sub_iff_add_eq'] at hc
        rw [hc,sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _)]
        abel
      · rw [unpack_xor,map_add,hun,hun,hP.2.2,hP.2.2,unpack_xor])
  refine ⟨Q,Y,f,l,⟨hgr,fi,fp,c1.zero,c1.cross_eq,fun x => ?_⟩⟩
  rw [hp x,hzero x,map_zero,zero_add]

end Fix

#print axioms prescribe
#print axioms points_fixer

end Gruppen2048.Binary.Third.Support
