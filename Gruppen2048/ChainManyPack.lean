module

public import Gruppen2048.ChainManySum

/-! # Gepackte Spalten des Systems -/

@[expose] public section

namespace Gruppen2048.Chain.Many

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold Gruppen2048.Chain.Cell

variable {d k l m : ℕ}

/-! ## Blöcke -/

def wid (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => m + wid m k

def blk (m : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k+1, f => catBits m (f 0) (blk m k fun i => f (i+1))

section
variable {V : Type} [AddCommGroup V] [Module F V]

def headTail (V : Type) [AddCommGroup V] [Module F V] (k : ℕ) : (Fin (k+1) → V) →ₗ[F] V × (Fin k → V) where
  toFun q := (q 0,fun i => q i.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def blkMap (e : V →ₗ[F] Vec m) : (k : ℕ) → (Fin k → V) →ₗ[F] Vec (wid m k)
  | 0 => 0
  | k+1 => (catMap e (blkMap e k)).comp (headTail V k)

theorem blkMap_injective (e : V →ₗ[F] Vec m) (he : Function.Injective e) : ∀ k, Function.Injective (blkMap e k)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | k+1 => by
    intro a b h
    have h1 := catMap_injective _ _ he (blkMap_injective e he k) h
    have h2 : a 0 = b 0 := congrArg Prod.fst h1
    have h3 : (fun i : Fin k => a i.succ) = fun i => b i.succ := congrArg Prod.snd h1
    funext i
    exact Fin.cases h2 (fun i => congrFun h3 i) i

theorem blk_ok (e : V →ₗ[F] Vec m) : ∀ (k : ℕ) (f : ℕ → ℕ) (q : Fin k → V), (∀ i : Fin k, unpack m (f i.val) = e (q i)) →
    unpack (wid m k) (blk m k f) = blkMap e k q
  | 0, _, _, _ => funext fun i => absurd i.isLt (Nat.not_lt_zero _)
  | k+1, f, q, h => unpack_cat e (blkMap e k) (h 0) (blk_ok e k _ (fun i => q i.succ) fun i => h i.succ)
end

variable {P : First d} {A : First k} {C b : Covec d} {u : Fin k → Covec d}
variable {ps : Places} {ts : List Test} {gs fs as us : List ℕ}

/-! ## Gemeinsame Kodierung -/

noncomputable def wideCodec (hp : GoodPlaces d m ps) (ts : List Test) (k l : ℕ) :
    Wide d k l →ₗ[F] Vec (ts.length + (wid m k + (d + (m + wid m l)))) :=
  catMap (readLaw d ts) (catMap (blkMap (coeffCodec hp).toLinearMap k)
    (catMap (covecCodec d) (catMap (coeffCodec hp).toLinearMap (blkMap (coeffCodec hp).toLinearMap l))))

theorem wideCodec_injective (hp : GoodPlaces d m ps) (ht : Covers d ts) : Function.Injective (wideCodec hp ts k l) :=
  catMap_injective _ _ (readLaw_injective ht) (catMap_injective _ _ (blkMap_injective _ (coeffCodec hp).injective k)
    (catMap_injective _ _ (covecCodec_injective d) (catMap_injective _ _ (coeffCodec hp).injective
      (blkMap_injective _ (coeffCodec hp).injective l))))

def pack5 (T d m k : ℕ) (a e t w c : ℕ) : ℕ := catBits T a (catBits (wid m k) e (catBits d t (catBits m w c)))

theorem pack5_ok (hp : GoodPlaces d m ps) (ts : List Test) {a e t w c : ℕ} {z : Wide d k l}
    (h1 : unpack ts.length a = readLaw d ts z.1) (h2 : unpack (wid m k) e = blkMap (coeffCodec hp).toLinearMap k z.2.1)
    (h3 : unpack d t = covecCodec d z.2.2.1) (h4 : unpack m w = coeffCodec hp z.2.2.2.1)
    (h5 : unpack (wid m l) c = blkMap (coeffCodec hp).toLinearMap l z.2.2.2.2) :
    unpack (ts.length + (wid m k + (d + (m + wid m l)))) (pack5 ts.length d m k a e t w c) = wideCodec hp ts k l z :=
  unpack_cat _ _ h1 (unpack_cat _ _ h2 (unpack_cat _ _ h3 (unpack_cat _ _ h4 h5)))

theorem zero_ok {V : Type} [AddCommGroup V] [Module F V] {n : ℕ} (e : V →ₗ[F] Vec n) : unpack n 0 = e 0 := by
  rw [unpack_zero,map_zero]

/-- Erzeugende Spalten eines linearen Anteils. -/
theorem words_range {X W ι : Type} [AddCommGroup X] [Module F X] [AddCommGroup W] [Module F W] {n : ℕ}
    (e : W →ₗ[F] Vec n) (f : X →ₗ[F] W) (g : ι → X) (hg : Submodule.span F (Set.range g) = ⊤) (xs : List ℕ)
    (h1 : ∀ i, ∃ x ∈ xs, unpack n x = e (f (g i))) (h2 : ∀ x ∈ xs, ∃ i, unpack n x = e (f (g i))) :
    Submodule.span F (values n xs) = (LinearMap.range f).map e := by
  rw [LinearMap.range_eq_map,← hg,Submodule.map_span,Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := h2 x hx
    exact ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,hi.symm⟩
  · rintro ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩
    obtain ⟨x,hx,hi⟩ := h1 i
    exact ⟨x,hx,hi⟩

theorem range_span {X W : Type} [AddCommGroup X] [Module F X] {n : ℕ} [AddCommGroup W] [Module F W]
    (e : W →ₗ[F] Vec n) (f : X →ₗ[F] W) {N : ℕ} (g : Fin N → X) (hg : Submodule.span F (Set.range g) = ⊤) (w : ℕ → ℕ)
    (h : ∀ i : Fin N, unpack n (w i.val) = e (f (g i))) :
    Submodule.span F (values n ((List.range N).map w)) = (LinearMap.range f).map e := by
  refine words_range e f g hg _ (fun i => ⟨_,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩,h i⟩) ?_
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact ⟨⟨i,List.mem_range.mp hi⟩,h ⟨i,_⟩⟩

theorem unit_span (n : ℕ) : Submodule.span F (Set.range (unit (d := n))) = ⊤ := by
  refine eq_top_iff.mpr fun w _ => ?_
  rw [vec_sum w]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

theorem coord_span (n : ℕ) : Submodule.span F (Set.range (coordForm (d := n))) = ⊤ := by
  refine eq_top_iff.mpr fun l _ => ?_
  rw [covec_eq_sum l]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

noncomputable def place (hp : GoodPlaces d m ps) (p : Fin m) : Coeffs d := (coeffCodec hp).symm (unit p)

theorem place_span (hp : GoodPlaces d m ps) : Submodule.span F (Set.range (place hp)) = ⊤ := by
  refine eq_top_iff.mpr fun c _ => ?_
  rw [← sum_coord_unit (coeffCodec hp) c]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p,rfl⟩)

theorem place_code (hp : GoodPlaces d m ps) (p : Fin m) : unpack m (2^p.val) = coeffCodec hp (place hp p) := by
  rw [place,LinearEquiv.apply_symm_apply,unpack_pow]

theorem single_span (hp : GoodPlaces d m ps) (k : ℕ) :
    Submodule.span F (Set.range fun z : Fin k × Fin m => (Pi.single z.1 (place hp z.2) : Forms d k)) = ⊤ := by
  refine eq_top_iff.mpr fun q _ => ?_
  have h : q = ∑ j, Pi.single j (q j) := (Finset.univ_sum_single q).symm
  rw [h]
  refine Submodule.sum_mem _ fun j _ => ?_
  let f : Coeffs d →ₗ[F] Forms d k := LinearMap.single F (fun _ => Coeffs d) j
  change f (q j) ∈ _
  rw [← sum_coord_unit (coeffCodec hp) (q j),map_sum]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j,p),rfl⟩)

theorem comb_single (y : Vec k) (j : Fin k) (c : Coeffs d) : comb y (Pi.single j c) = y j • c := by
  rw [comb_apply,Fintype.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i hi; rw [Pi.single_eq_of_ne hi,smul_zero]

theorem ite_word {V : Type} [AddCommGroup V] [Module F V] {n : ℕ} (e : V →ₗ[F] Vec n) {x : ℕ} {c : V} (h : unpack n x = e c)
    (b : Bool) : unpack n (if b then x else 0) = e ((if b then (1:F) else 0) • c) := by
  cases b
  · rw [ite_eq_right (by decide),ite_eq_right (by decide),zero_smul,unpack_zero,map_zero]
  · rw [ite_eq_left rfl,ite_eq_left rfl,one_smul,h]

/-! ## Die einzelnen Spalten -/

/-- Gepackte Tabellen zu den Zeilen von μ. -/
def tabs (d m : ℕ) (ps : Places) (ts : List Test) (us : List ℕ) : List (List ℕ) := us.map (table d m ps ts)

def wordQ (d m k T : ℕ) (tb : List (List ℕ)) (fs as : List ℕ) (y : ℕ) (L : List ℕ) (j p : ℕ) : ℕ :=
  pack5 T d m k (tb[j]!)[p]! (blk m k fun i => (if i == j then 2^p else 0) ^^^ (if as[j]!.testBit i then fs[p]! else 0)) 0
    (if y.testBit j then 2^p else 0) (blk m L.length fun a => if L[a]!.testBit j then 2^p else 0)

/-- Die Codes us beschreiben die Zeilen von μ. -/
def Coded (us : List ℕ) (u : Fin k → Covec d) : Prop := us.length = k ∧ ∀ j : Fin k, us[j.val]! = covecCode (u j)

theorem wordQ_ok (hp : GoodPlaces d m ps) (ts : List Test) (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs)
    (ha : Encodes A as) (hu : Coded us u) (y : ℕ) (L : List ℕ) (j : Fin k) (p : Fin m) :
    unpack (ts.length + (wid m k + (d + (m + wid m L.length)))) (wordQ d m k ts.length (tabs d m ps ts us) fs as y L j.val p.val) =
      wideCodec hp ts k L.length (colQ P A u (unpack k y) (rows L) (Pi.single j (place hp p))) := by
  refine pack5_ok hp ts ?_ ?_ ?_ ?_ ?_
  · change _ = readLaw d ts (lawQ u (Pi.single j (place hp p)))
    have h1 : (tabs d m ps ts us)[j.val]! = table d m ps ts (covecCode (u j)) := by
      have hj : j.val < us.length := hu.1 ▸ j.isLt
      rw [tabs,getElem!_pos (us.map _) j.val (by rw [List.length_map]; exact hj),List.getElem_map,← hu.2 j,getElem!_pos us j.val hj]
    have h2 : lawQ u (Pi.single j (place hp p)) = lawMap d (fill (u j,0) (place hp p)) := by
      rw [lawQ,LinearMap.sum_apply,Fintype.sum_eq_single j]
      · change lawMap d (fill (u j,0) ((Pi.single j (place hp p) : Forms d k) j)) = _
        rw [Pi.single_eq_same]
      · intro i hi
        change lawMap d (fill (u i,0) ((Pi.single j (place hp p) : Forms d k) i)) = _
        rw [Pi.single_eq_of_ne hi,map_zero,map_zero]
    rw [h1,h2]
    exact table_entry hp ts p (target_low (u j))
  · refine blk_ok _ k _ _ fun i => ?_
    change _ = coeffCodec hp ((Pi.single j (place hp p) : Forms d k) i + changeCoeffs P 1 (comb (fun j => A (unit j) i) (Pi.single j (place hp p))))
    rw [comb_single,map_add,unpack_xor]
    congr 1
    · by_cases h : i = j
      · rw [h,Pi.single_eq_same,ite_eq_left (beq_self_eq_true j.val),place_code hp]
      · rw [Pi.single_eq_of_ne h,map_zero,ite_eq_right (fun e => h (Fin.ext (beq_iff_eq.mp e))),unpack_zero]
    · rw [map_smul]
      have h1 : A (unit j) i = if as[j.val]!.testBit i.val then 1 else 0 := by rw [ha.2.2 j]; rfl
      rw [h1]
      exact ite_word (coeffCodec hp).toLinearMap (hf.2.2 p).symm _
  · exact zero_ok (covecCodec d)
  · change _ = coeffCodec hp (comb (unpack k y) (Pi.single j (place hp p)))
    rw [comb_single]
    exact ite_word (coeffCodec hp).toLinearMap (place_code hp p) _
  · refine blk_ok _ _ _ _ fun a => ?_
    change _ = coeffCodec hp (comb (rows L a) (Pi.single j (place hp p)))
    rw [comb_single,getElem!_pos L a.val a.isLt]
    exact ite_word (coeffCodec hp).toLinearMap (place_code hp p) _

def wordT (d m k T : ℕ) (ps : Places) (ts : List Test) (gs : List ℕ) (Q i : ℕ) : ℕ :=
  pack5 T d m k (applyBits (table d m ps ts (2^i)) Q) 0 (2^i ^^^ applyBits gs (2^i)) 0 0

theorem wordT_ok (hp : GoodPlaces d m ps) (ts : List Test) (hg : DualColumns P gs) (i : Fin d) :
    unpack (ts.length + (wid m k + (d + (m + wid m l)))) (wordT d m k ts.length ps ts gs (lineWord ps (covecCode C) (covecCode b)) i.val) =
      wideCodec hp ts k l (colT P C b (coordForm i)) := by
  have hc : 2^i.val = covecCode (coordForm i) := (covec_coord i).symm
  refine pack5_ok hp ts ?_ (zero_ok _) ?_ (zero_ok (coeffCodec hp).toLinearMap) (zero_ok _)
  · rw [hc]; exact table_apply hp ts (target_low _) (lineWord_eq hp C b)
  · rw [hc,hg.apply,← covec_add,covecCodec_code]; rfl

def wordX (d m k T : ℕ) (us : List ℕ) (Q j : ℕ) : ℕ := pack5 T d m k 0 (blk m k fun i => if i == j then Q else 0) us[j]! 0 0

theorem spread_single (hp : GoodPlaces d m ps) (n : ℕ) (j : Fin n) :
    unpack (wid m n) (blk m n fun i => if i == j.val then lineWord ps (covecCode C) (covecCode b) else 0) =
      blkMap (coeffCodec hp).toLinearMap n (spreadX C b (unit j)) := by
  refine blk_ok _ n _ _ fun i => ?_
  change _ = coeffCodec hp ((if j = i then (1:F) else 0) • lineForm C b)
  have := ite_word (coeffCodec hp).toLinearMap (lineWord_eq hp C b) (i.val == j.val)
  rw [this]
  change coeffCodec hp _ = _
  congr 2
  by_cases h : j = i
  · rw [ite_eq_left h,h,ite_eq_left (beq_self_eq_true i.val)]
  · rw [ite_eq_right h,ite_eq_right (fun e => h (Fin.ext (beq_iff_eq.mp e).symm))]

theorem wordX_ok (hp : GoodPlaces d m ps) (ts : List Test) (hu : Coded us u) (j : Fin k) :
    unpack (ts.length + (wid m k + (d + (m + wid m l)))) (wordX d m k ts.length us (lineWord ps (covecCode C) (covecCode b)) j.val) =
      wideCodec hp ts k l (colX C b u (unit j)) := by
  refine pack5_ok hp ts (zero_ok _) (spread_single hp k j) ?_ (zero_ok (coeffCodec hp).toLinearMap) (zero_ok _)
  change _ = covecCodec d (muX u (unit j))
  rw [muX_unit,hu.2 j,covecCodec_code]

def wordO (d m k T : ℕ) (tb : List ℕ) (p : ℕ) : ℕ := pack5 T d m k tb[p]! 0 0 0 0

theorem wordO_ok (hp : GoodPlaces d m ps) (ts : List Test) (p : Fin m) :
    unpack (ts.length + (wid m k + (d + (m + wid m l)))) (wordO d m k ts.length (table d m ps ts (covecCode C ^^^ 2^d)) p.val) =
      wideCodec hp ts k l (colO C (place hp p)) :=
  pack5_ok hp ts (table_entry hp ts p (target_one C)) (zero_ok _) (zero_ok _) (zero_ok (coeffCodec hp).toLinearMap) (zero_ok _)

def wordB (d m k T w : ℕ) : ℕ := pack5 T d m k 0 0 0 w 0

theorem wordB_ok (hp : GoodPlaces d m ps) (ts : List Test) (B : Submodule F (Coeffs d)) (c : B) {w : ℕ} (h : unpack m w = coeffCodec hp c.1) :
    unpack (ts.length + (wid m k + (d + (m + wid m l)))) (wordB d m k ts.length w) = wideCodec hp ts k l (colB B c) :=
  pack5_ok hp ts (zero_ok _) (zero_ok _) (zero_ok _) h (zero_ok _)

def wordL (d m k T l Q a : ℕ) : ℕ := pack5 T d m k 0 0 0 0 (blk m l fun i => if i == a then Q else 0)

theorem wordL_ok (hp : GoodPlaces d m ps) (ts : List Test) (a : Fin l) :
    unpack (ts.length + (wid m k + (d + (m + wid m l)))) (wordL d m k ts.length l (lineWord ps (covecCode C) (covecCode b)) a.val) =
      wideCodec hp ts k l (colL C b (unit a)) :=
  pack5_ok hp ts (zero_ok _) (zero_ok _) (zero_ok _) (zero_ok (coeffCodec hp).toLinearMap) (spread_single hp l a)

/-! ## Verschiebungen und Rang -/

def groundWords (d m : ℕ) (ps : Places) (fs : List ℕ) (C : ℕ) (us : List ℕ) : List ℕ :=
  deltaWords m fs ++ (supportWords d ps C ++ us.flatMap fun u => (List.range d).map fun i => productWord ps u (2^i))

theorem product_span (hp : GoodPlaces d m ps) (v : Covec d) :
    Submodule.span F (vectors (coeffCodec hp) ((List.range d).map fun i => productWord ps (covecCode v) (2^i))) = LinearMap.range (prodLin v) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro w ⟨x,hx,hv⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    refine ⟨coordForm ⟨i,List.mem_range.mp hi⟩,(coeffCodec hp).injective ?_⟩
    rw [hv]
    have := productWord_eq hp v (coordForm ⟨i,List.mem_range.mp hi⟩)
    rw [covec_coord] at this; exact this.symm
  · rintro _ ⟨l,rfl⟩
    rw [covec_eq_sum l,map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩,?_⟩)
    have := productWord_eq hp v (coordForm i)
    rw [covec_coord] at this; exact this.symm

theorem ground_span (hp : GoodPlaces d m ps) (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs) (hu : Coded us u) :
    ground P C u = Submodule.span F (vectors (coeffCodec hp) (groundWords d m ps fs (covecCode C) us)) := by
  have h1 : Submodule.span F (vectors (coeffCodec hp) (us.flatMap fun u => (List.range d).map fun i => productWord ps u (2^i))) =
      ⨆ j, LinearMap.range (prodLin (u j)) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro w ⟨x,hx,hv⟩
      obtain ⟨c,hc,hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
      have hj' : j < k := hu.1 ▸ hj
      have h2 := hu.2 ⟨j,hj'⟩
      rw [getElem!_pos us j hj] at h2
      rw [h2] at hx
      refine Submodule.mem_iSup_of_mem ⟨j,hj'⟩ ?_
      rw [← product_span hp]
      exact Submodule.subset_span ⟨x,hx,hv⟩
    · refine iSup_le fun j => ?_
      rw [← product_span hp]
      refine Submodule.span_mono ?_
      rintro w ⟨x,hx,hv⟩
      have hj : j.val < us.length := hu.1 ▸ j.isLt
      have h2 := hu.2 j
      rw [getElem!_pos us j.val hj] at h2
      exact ⟨x,List.mem_flatMap.mpr ⟨_,List.getElem_mem hj,by rw [h2]; exact hx⟩,hv⟩
  rw [groundWords,vectors_append,vectors_append,Submodule.span_union,Submodule.span_union,h1,
    deltaWords_span hf,supportWords_span,lineLinear_range]
  rfl

theorem span_rank (hp : GoodPlaces d m ps) (ws : List ℕ) :
    boundedRank m ws = Module.finrank F (Submodule.span F (vectors (coeffCodec hp) ws)) := by
  refine boundedRank_of_span (coeffCodec hp).toLinearMap (coeffCodec hp).injective _ _ ?_
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(coeffCodec hp).symm (unpack m x),⟨x,hx,(coeffCodec hp).apply_symm_apply _⟩,(coeffCodec hp).apply_symm_apply _⟩
  · rintro ⟨c,⟨x,hx,hc⟩,rfl⟩
    exact ⟨x,hx,hc.symm⟩

/-- Alle Spalten. -/
def columns (d m k : ℕ) (ps : Places) (ts : List Test) (gs fs as : List ℕ) (C Q : ℕ) (us W : List ℕ) (y : ℕ) (L : List ℕ) : List ℕ :=
  let T := ts.length
  let tb := tabs d m ps ts us
  let tt := table d m ps ts (C ^^^ 2^d)
  ((List.range k).flatMap fun j => (List.range m).map fun p => wordQ d m k T tb fs as y L j p) ++
    ((List.range d).map (wordT d m k T ps ts gs Q) ++ ((List.range k).map (wordX d m k T us Q) ++
      ((List.range m).map (wordO d m k T tt) ++ (W.map (wordB d m k T) ++ (List.range L.length).map (wordL d m k T L.length Q)))))

theorem coprod_range {X Y Z : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
    (f : X →ₗ[F] Z) (g : Y →ₗ[F] Z) : LinearMap.range (f.coprod g) = LinearMap.range f ⊔ LinearMap.range g :=
  LinearMap.range_coprod f g

theorem columns_rank (hp : GoodPlaces d m ps) (ht : Covers d ts) (hg : DualColumns P gs)
    (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs) (ha : Encodes A as) (hu : Coded us u)
    (B : Submodule F (Coeffs d)) {W : List ℕ} (hB : B = Submodule.span F (vectors (coeffCodec hp) W)) (y : ℕ) (L : List ℕ) :
    boundedRank (ts.length + (wid m k + (d + (m + wid m L.length))))
      (columns d m k ps ts gs fs as (covecCode C) (lineWord ps (covecCode C) (covecCode b)) us W y L) =
      Module.finrank F (LinearMap.range (whole P A C b u B (unpack k y) (rows L))) := by
  refine boundedRank_of_span (wideCodec hp ts k L.length) (wideCodec_injective hp ht) _ _ ?_
  have s1 := words_range (wideCodec hp ts k L.length) (colQ P A u (unpack k y) (rows L)) _ (single_span hp k)
    ((List.range k).flatMap fun j => (List.range m).map fun p => wordQ d m k ts.length (tabs d m ps ts us) fs as y L j p)
    (fun z => ⟨_,List.mem_flatMap.mpr ⟨z.1.val,List.mem_range.mpr z.1.isLt,List.mem_map.mpr ⟨z.2.val,List.mem_range.mpr z.2.isLt,rfl⟩⟩,
      wordQ_ok hp ts hf ha hu y L z.1 z.2⟩)
    (fun x hx => by
      obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hx
      exact ⟨(⟨j,List.mem_range.mp hj⟩,⟨p,List.mem_range.mp hp'⟩),wordQ_ok hp ts hf ha hu y L ⟨j,_⟩ ⟨p,_⟩⟩)
  have s2 := range_span (wideCodec hp ts k L.length) (colT P C b) coordForm (coord_span d) _ (wordT_ok hp ts hg)
  have s3 := range_span (wideCodec hp ts k L.length) (colX C b u) unit (unit_span k) _ (wordX_ok hp ts hu)
  have s4 := range_span (wideCodec hp ts k L.length) (colO C) (place hp) (place_span hp) _ (wordO_ok hp ts)
  have s6 := range_span (wideCodec hp ts k L.length) (colL (k := k) C b) unit (unit_span L.length) _ (wordL_ok hp ts)
  have s5 : Submodule.span F (values (ts.length + (wid m k + (d + (m + wid m L.length)))) (W.map (wordB d m k ts.length))) =
      (LinearMap.range (colB (k := k) (l := L.length) B)).map (wideCodec hp ts k L.length) := by
    let ι := {c : Coeffs d // c ∈ vectors (coeffCodec hp) W}
    let g : ι → B := fun c => ⟨c.1,hB ▸ Submodule.subset_span c.2⟩
    have hs : Submodule.span F (Set.range g) = ⊤ := by
      apply Submodule.map_injective_of_injective B.injective_subtype
      rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype]
      conv_rhs => rw [hB]
      congr 1
      ext c
      constructor
      · rintro ⟨_,⟨c,rfl⟩,rfl⟩; exact c.2
      · intro h; exact ⟨g ⟨c,h⟩,⟨⟨c,h⟩,rfl⟩,rfl⟩
    refine words_range _ _ g hs _ ?_ ?_
    · rintro ⟨c,x,hx,hc⟩
      exact ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,wordB_ok hp ts B _ hc.symm⟩
    · intro x hx
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
      exact ⟨⟨(coeffCodec hp).symm (unpack m w),w,hw,(coeffCodec hp).apply_symm_apply _⟩,
        wordB_ok hp ts B _ ((coeffCodec hp).apply_symm_apply _).symm⟩
  unfold columns whole
  dsimp only
  rw [values_append,values_append,values_append,values_append,values_append,Submodule.span_union,Submodule.span_union,Submodule.span_union,
    Submodule.span_union,Submodule.span_union,s1,s2,s3,s4,s5,s6]
  simp only [LinearMap.range_coprod,Submodule.map_sup,sup_assoc]

/-! ## Der ausführbare Wert -/

def worthCell (d m k : ℕ) (ps : Places) (ts : List Test) (gs fs as : List ℕ) (ls : List (List ℕ × ℤ)) (C b : ℕ) (us : List ℕ) : ℤ :=
  let W := groundWords d m ps fs C us
  let r := boundedRank m W
  let Q := lineWord ps C b
  let c := if C = 0 then d else d-1
  2^(m-r) * ((List.range (2^k)).map fun y => (ls.map fun p =>
    p.2 * 2^(k*m+(d+k)+(m+(r+p.1.length)) - boundedRank (ts.length + (wid m k + (d + (m + wid m p.1.length))))
      (columns d m k ps ts gs fs as C Q us W y p.1) - c)).sum).sum

theorem unpack_bounded_inj {n x y : ℕ} (hx : x < 2^n) (hy : y < 2^n) (h : unpack n x = unpack n y) : x = y := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < n
  · have h1 : (if x.testBit i then (1:F) else 0) = if y.testBit i then 1 else 0 := congrFun h ⟨i,hi⟩
    revert h1
    generalize x.testBit i = a; generalize y.testBit i = b
    revert a b; decide
  · have h2 : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le h2),Nat.testBit_lt_two_pow (hy.trans_le h2)]

theorem sum_vec (w : Vec k → ℤ) : ∑ y : Vec k, w y = ((List.range (2^k)).map fun y => w (unpack k y)).sum := by
  let e : Fin (2^k) ≃ Vec k := Equiv.ofBijective (fun i => unpack k i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y h => Fin.ext (unpack_bounded_inj x.isLt y.isLt h),by simp [Vec,F,ZMod.card]⟩)
  rw [← Equiv.sum_comp e w]
  change ∑ i : Fin (2^k), w (unpack k i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => w (unpack k i))]
  suffices h : ∀ n : ℕ, (∑ i ∈ Finset.range n, w (unpack k i)) = ((List.range n).map fun y => w (unpack k y)).sum from h _
  intro n
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ,List.range_succ,ih]

theorem worth_value (hp : GoodPlaces d m ps) (ht : Covers d ts) (hg : DualColumns P gs) (ha : Encodes A as) (hu : Coded us u)
    (hQ : lineForm C b ≠ 0) (ls : List (List ℕ × ℤ)) :
    worth P A ls C b u = worthCell d m k ps ts gs (coeffWords ps gs) as ls (covecCode C) (covecCode b) us := by
  classical
  have hf := coeffWords_ok hp hg
  have h2 : Module.finrank F (Coeffs d) = m := (coeffCodec hp).finrank_eq.trans (Module.finrank_fin_fun F)
  have hB := ground_span (C := C) hp hf hu
  have hr : boundedRank m (groundWords d m ps (coeffWords ps gs) (covecCode C) us) = Module.finrank F (ground P C u) := by
    rw [span_rank hp,← hB]
  have hq := (ground P C u).finrank_quotient_add_finrank
  have h3 := lineLinear_rank C
  rw [lineLinear_range] at h3
  have h4 : (if C = 0 then d else d-1) = if covecCode C = 0 then d else d-1 := by
    by_cases h : C = 0
    · rw [ite_eq_left h,ite_eq_left ((validPair_code_zero C).mpr h)]
    · rw [ite_eq_right h,ite_eq_right (fun e => h ((validPair_code_zero C).mp e))]
  rw [worth,sum_vec]
  unfold worthCell
  dsimp only
  rw [hr,show Module.finrank F (Coeffs d ⧸ ground P C u) = m - Module.finrank F (ground P C u) by omega]
  congr 2
  refine List.map_congr_left fun y _ => congrArg List.sum (List.map_congr_left fun p _ => ?_)
  rw [meets_card P A u _ _ _ hQ,← columns_rank hp ht hg hf ha hu _ hB y p.1,h2,h3,h4]
  push_cast; rfl

end Gruppen2048.Chain.Many
