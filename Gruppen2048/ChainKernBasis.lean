module

public import Gruppen2048.ChainKernTag
public import Gruppen2048.PcMaskSpan
public import Gruppen2048.PcGrowthCols
public import Gruppen2048.PcPairLinear
public import Gruppen2048.PcPacked
public import Gruppen2048.FlatMask

/-! # Koordinaten auf den normalen Masken und affine Wörter -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.PC Gruppen2048.PC.Mark Gruppen2048.PC.Plane
open Gruppen2048.Flat.Mask (Word Gate gate act flipAt Orbits)

/-- Die Bits an den Stellen ps. -/
def gather : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p::ps, b => Nat.bit (b.testBit p) (gather ps b)

theorem gather_bit (ps : List ℕ) (b k : ℕ) (hk : k < ps.length) : (gather ps b).testBit k = b.testBit ps[k] := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
    cases k with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ k => rw [gather,Nat.testBit_bit_succ]; exact ih k (by simpa using hk)

theorem gather_lt (ps : List ℕ) (b : ℕ) : gather ps b < 2^ps.length := by
  induction ps with
  | nil => exact Nat.one_pos
  | cons p ps ih => rw [gather,List.length_cons,pow_succ,Nat.bit_val]; cases b.testBit p <;> simp <;> omega

theorem gather_xor (ps : List ℕ) (a b : ℕ) : gather ps (a ^^^ b) = gather ps a ^^^ gather ps b := by
  induction ps with
  | nil => exact (Nat.xor_self 0).symm
  | cons p ps ih =>
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_xor,gather,gather,gather]
    cases k with
    | zero => simp only [Nat.testBit_bit_zero,Nat.testBit_xor]
    | succ k => simp only [Nat.testBit_bit_succ,ih,Nat.testBit_xor]

theorem gather_zero (ps : List ℕ) : gather ps 0 = 0 := by
  have := gather_xor ps 0 0; rwa [Nat.xor_self,Nat.xor_self] at this

theorem applyBits_xor' (cs : List ℕ) (a b : ℕ) : applyBits cs (a ^^^ b) = applyBits cs a ^^^ applyBits cs b := by
  induction cs generalizing a b with
  | nil => exact (Nat.xor_self 0).symm
  | cons c cs ih =>
    simp only [applyBits]
    rw [Nat.testBit_xor,Nat.shiftRight_xor_distrib,ih]
    refine Nat.eq_of_testBit_eq fun k => ?_
    simp only [Nat.testBit_xor]
    cases a.testBit 0 <;> cases b.testBit 0 <;> cases h1 : (applyBits cs (a>>>1)).testBit k <;>
      cases h2 : (applyBits cs (b>>>1)).testBit k <;> cases h3 : c.testBit k <;> simp [h1,h2,h3]

theorem applyBits_zero' (cs : List ℕ) : applyBits cs 0 = 0 := by
  have := applyBits_xor' cs 0 0; rwa [Nat.xor_self,Nat.xor_self] at this

theorem applyBits_map (f : ℕ → ℕ) (h0 : f 0 = 0) (hx : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (cs : List ℕ) (n : ℕ) :
    f (applyBits cs n) = applyBits (cs.map f) n := by
  induction cs generalizing n with
  | nil => exact h0
  | cons c cs ih => simp only [applyBits,List.map_cons,hx,ih]; split <;> simp [h0]

theorem applyBits_pow (cs : List ℕ) (k : ℕ) (hk : k < cs.length) : applyBits cs (2^k) = cs[k] := by
  induction cs generalizing k with
  | nil => simp at hk
  | cons c cs ih =>
    cases k with
    | zero => simp [applyBits,applyBits_zero']
    | succ k =>
      have h1 : (2^(k+1)).testBit 0 = false := by rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      have h2 : (2^(k+1)) >>> 1 = 2^k := by rw [Nat.shiftRight_eq_div_pow,pow_succ]; omega
      rw [applyBits,h1,h2,ih k (by simpa using hk)]; simp

theorem linear_ext {f g : ℕ → ℕ} {m : ℕ} (hf : ∀ a < 2^m, ∀ b < 2^m, f (a ^^^ b) ^^^ f 0 = f a ^^^ f b)
    (hg : ∀ a < 2^m, ∀ b < 2^m, g (a ^^^ b) ^^^ g 0 = g a ^^^ g b) (h0 : f 0 = g 0) (hk : ∀ k < m, f (2^k) = g (2^k)) :
    ∀ n < 2^m, f n = g n := by
  suffices ∀ k ≤ m, ∀ n < 2^k, f n = g n from this m le_rfl
  intro k
  induction k with
  | zero => intro _ n hn; rw [show n = 0 by simpa using hn,h0]
  | succ k ih =>
    intro hkm n hn
    by_cases h : n < 2^k
    · exact ih (by omega) n h
    have le {l : ℕ} (hl : l ≤ m) {x : ℕ} (hx : x < 2^l) : x < 2^m := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hl)
    have hr : n ^^^ 2^k < 2^k := by
      refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
      rw [Nat.testBit_xor,Nat.testBit_two_pow]
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (not_lt.mp h) hn]; simp
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hi))]; simp; omega
    have he : n = (n ^^^ 2^k) ^^^ 2^k := by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    have p := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : k < m)
    have h1 := hf _ (le (by omega) hr) _ p
    have h2 := hg _ (le (by omega) hr) _ p
    rw [← he] at h1 h2
    rw [ih (by omega) _ hr,hk k (by omega),← h2,h0] at h1
    have h2 := congrArg (· ^^^ g 0) h1
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using h2

/-! ### Affine Wörter -/

theorem add_bit {x i : ℕ} (h : x.testBit i = false) : 2^i + x = x ^^^ 2^i := by
  have hd := Nat.div_add_mod x (2^(i+1))
  set q := x / 2^(i+1)
  set r := x % 2^(i+1)
  have hr : r < 2^(i+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hr0 : r.testBit i = false := by rw [Nat.testBit_mod_two_pow]; simp [h]
  have hr' : r < 2^i := by
    by_contra hc
    rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (not_lt.mp hc) hr] at hr0; cases hr0
  have hp : 2^(i+1) = 2^i*2 := pow_succ 2 i
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  rcases lt_trichotomy k i with hk | rfl | hk
  · rw [Nat.testBit_two_pow_add_gt hk,decide_eq_false (by omega),Bool.xor_false]
  · rw [Nat.testBit_two_pow_add_eq,h,decide_eq_true rfl]; rfl
  · have e : 2^i + x = 2^(i+1)*q + (2^i+r) := by omega
    have h1 : (2^i+x).testBit k = q.testBit (k-(i+1)) := by
      rw [e,Nat.testBit_two_pow_mul_add _ (by omega),ite_eq_right (by omega)]
    have h2 : x.testBit k = q.testBit (k-(i+1)) := by
      rw [← hd,Nat.testBit_two_pow_mul_add _ hr,ite_eq_right (by omega)]
    rw [h1,h2,decide_eq_false (by omega),Bool.xor_false]

theorem flip_xor (i x : ℕ) : flipAt i x = x ^^^ 2^i := by
  unfold flipAt
  split
  · rename_i h
    have he : x = 2^i + (x - 2^i) := by have := Nat.ge_two_pow_of_testBit h; omega
    have h0 : (x-2^i).testBit i = false := by
      have := Nat.testBit_two_pow_add_eq (x-2^i) i
      rw [← he,h] at this; simpa using this
    have h1 := add_bit h0
    rw [← he] at h1
    conv_rhs => rw [h1]
    rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  · rename_i h
    exact add_bit (by simpa using h)

def tilt (m : ℕ) (g : Gate) (x : ℕ) : ℕ := if g.1 < m ∧ (m ≤ g.2 ∨ x.testBit g.2 = true) then x ^^^ 2^g.1 else x

def tilts (m : ℕ) : Word → ℕ → ℕ
  | [], x => x
  | g::gs, x => tilts m gs (tilt m g x)

theorem gate_val (m : ℕ) (g : Gate) (x : Fin (2^m)) : (gate m g x).val = tilt m g x.val := by
  unfold gate tilt
  by_cases h1 : g.1 < m
  · by_cases h2 : g.2 < m <;> by_cases h3 : x.val.testBit g.2 = true <;> simp [h1,h2,h3,flip_xor]
  · simp [h1]

theorem act_val (m : ℕ) (w : Word) (x : Fin (2^m)) : (act m w x).val = tilts m w x.val := by
  induction w generalizing x with
  | nil => rfl
  | cons g gs ih => rw [act,ih,tilts,gate_val]

theorem tilt_affine (m : ℕ) (g : Gate) (a b c : ℕ) : tilt m g (a ^^^ b ^^^ c) = tilt m g a ^^^ tilt m g b ^^^ tilt m g c := by
  unfold tilt
  by_cases h1 : g.1 < m
  · by_cases h2 : m ≤ g.2
    · simp only [h1,h2,true_or,and_self,ite_true]
      refine Nat.eq_of_testBit_eq fun k => ?_
      simp only [Nat.testBit_xor]
      cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> cases (2^g.1).testBit k <;> rfl
    · simp only [h1,h2,false_or,true_and,Nat.testBit_xor]
      refine Nat.eq_of_testBit_eq fun k => ?_
      cases a.testBit g.2 <;> cases b.testBit g.2 <;> cases c.testBit g.2 <;>
        simp [Nat.testBit_xor] <;>
        cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> cases (2^g.1).testBit k <;> simp_all
  · simp [h1]

theorem tilts_affine (m : ℕ) (w : Word) (a b c : ℕ) :
    tilts m w (a ^^^ b ^^^ c) = tilts m w a ^^^ tilts m w b ^^^ tilts m w c := by
  induction w generalizing a b c with
  | nil => rfl
  | cons g gs ih => rw [tilts,tilt_affine,ih]; rfl

theorem tilts_pair (m : ℕ) (w : Word) (a b : ℕ) : tilts m w (a ^^^ b) ^^^ tilts m w 0 = tilts m w a ^^^ tilts m w b := by
  have := tilts_affine m w a b 0
  rw [Nat.xor_zero] at this
  rw [this,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

/-- Das Wort w wirkt auf den unteren m Koordinaten wie die Matrix cs auf der Ebene „Koordinate m gleich eins“. -/
def fitsWord (m : ℕ) (cs : List ℕ) (w : Word) : Bool :=
  decide (cs.length = m+1) && (tilts m w 0 ^^^ 2^m == cs[m]!) &&
    (List.range m).all fun k => tilts m w (2^k) ^^^ 2^m == cs[k]! ^^^ cs[m]!

theorem fitsWord_sound {m : ℕ} {cs : List ℕ} {w : Word} (h : fitsWord m cs w = true) (n : ℕ) (hn : n < 2^m) :
    applyBits cs (n ^^^ 2^m) = tilts m w n ^^^ 2^m := by
  simp only [fitsWord,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨hl,h0⟩,hk⟩ := h
  have ap (k : ℕ) (h : k ≤ m) : applyBits cs (2^k) = cs[k]! := by
    rw [applyBits_pow cs k (by omega),getElem!_pos cs k (by omega)]
  refine linear_ext (f := fun n => applyBits cs (n ^^^ 2^m)) (g := fun n => tilts m w n ^^^ 2^m) (m := m) ?_ ?_ ?_ ?_ n hn
  · intro a _ b _
    simp only [applyBits_xor',applyBits_zero']
    refine Nat.eq_of_testBit_eq fun k => ?_
    simp only [Nat.testBit_xor,Nat.zero_testBit]
    cases (applyBits cs a).testBit k <;> cases (applyBits cs b).testBit k <;> cases (applyBits cs (2^m)).testBit k <;> rfl
  · intro a _ b _
    have h1 := tilts_pair m w a b
    refine Nat.eq_of_testBit_eq fun k => ?_
    have h2 := congrArg (fun t => t.testBit k) h1
    simp only [Nat.testBit_xor] at h2 ⊢
    revert h2
    cases (tilts m w (a^^^b)).testBit k <;> cases (tilts m w a).testBit k <;> cases (tilts m w b).testBit k <;>
      cases (tilts m w 0).testBit k <;> cases (2^m).testBit k <;> decide
  · change applyBits cs (0 ^^^ 2^m) = tilts m w 0 ^^^ 2^m
    rw [Nat.zero_xor,ap m le_rfl,h0]
  · intro k hk'
    change applyBits cs (2^k ^^^ 2^m) = tilts m w (2^k) ^^^ 2^m
    rw [applyBits_xor',ap m le_rfl,ap k (by omega),hk k hk']

/-! ### Basis der normalen Masken -/

/-- bs ist eine Basis der normalen Masken zu rs, und die Stellen pv sind deren Koordinaten. -/
def basisOK (rs : PC.Code) (bs pv : List ℕ) : Bool :=
  let rows := Tests.masks (extTests rs 0) ++ (pivots rs).map (fun i => 2^i)
  Tests.aligned (extTests rs 0) && decide (bs.length = pv.length) &&
    (kernelGens (liftSize rs) rows).all (fun g => applyBits bs (gather pv g) == g) &&
    bs.all (fun b => decide (b < 2^liftSize rs) && rows.all fun r => !parity (r &&& b)) &&
    (List.range bs.length).all fun k => gather pv bs[k]! == 2^k

structure Basis (rs : PC.Code) (bs pv : List ℕ) : Prop where
  len : bs.length = pv.length
  apply_gather : ∀ b ∈ normalBits rs, applyBits bs (gather pv b) = b
  normal : ∀ n, applyBits bs n ∈ normalBits rs
  gather_apply : ∀ n < 2^bs.length, gather pv (applyBits bs n) = n

theorem basisOK_sound {rs : PC.Code} {bs pv : List ℕ} (h : basisOK rs bs pv = true) : Basis rs bs pv := by
  simp only [basisOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq,List.mem_range] at h
  obtain ⟨⟨⟨⟨ha,hl⟩,hg⟩,hb⟩,hk⟩ := h
  have nb : normalBits rs = combos (normalCols rs) := by rw [normalBits_eq_ite,ite_eq_left ha]
  refine ⟨hl,fun b h => ?_,fun n => ?_,fun n hn => ?_⟩
  · rw [nb] at h
    have : ∀ gs : List ℕ, (∀ g ∈ gs, applyBits bs (gather pv g) = g) → ∀ b ∈ combos gs, applyBits bs (gather pv b) = b := by
      intro gs
      induction gs with
      | nil =>
        intro _ b hb
        rw [List.mem_singleton.mp hb,gather_zero,applyBits_zero']
      | cons g gs ih =>
        intro hh b hb
        rw [List.forall_mem_cons] at hh
        rcases (mem_combos_cons g gs b).mp hb with hb | ⟨y,hy,rfl⟩
        · exact ih hh.2 b hb
        · rw [gather_xor,applyBits_xor',hh.1,ih hh.2 y hy]
    exact this _ hg b h
  · rw [nb]
    refine (kernelGens_iff _ _ _).mpr ?_
    have hb' : ∀ b ∈ bs, b < 2^liftSize rs ∧ ∀ r ∈ Tests.masks (extTests rs 0) ++ (pivots rs).map (fun i => 2^i), parity (r &&& b) = false :=
      fun b h => ⟨(hb b h).1,fun r hr => by simpa using (hb b h).2 r hr⟩
    clear hb hg hk hl
    induction bs generalizing n with
    | nil => exact ⟨Nat.two_pow_pos _,fun r _ => by simp [applyBits,parity_zero]⟩
    | cons b bs ih =>
      rw [List.forall_mem_cons] at hb'
      obtain ⟨i1,i2⟩ := ih (n >>> 1) hb'.2
      rw [applyBits]
      split
      · refine ⟨Nat.xor_lt_two_pow hb'.1.1 i1,fun r hr => ?_⟩
        exact parity_and_xor_of (p := false) (q := false) (hb'.1.2 r hr) (i2 r hr)
      · rw [Nat.zero_xor]; exact ⟨i1,i2⟩
  · refine linear_ext (f := fun n => gather pv (applyBits bs n)) (g := id) (m := bs.length) ?_ ?_ ?_ ?_ n hn
    · intro a _ b _
      simp only [applyBits_xor',gather_xor,applyBits_zero',gather_zero,Nat.xor_zero]
    · intro a _ b _; exact Nat.xor_zero _
    · change gather pv (applyBits bs 0) = 0; rw [applyBits_zero',gather_zero]
    · intro k hk'
      change gather pv (applyBits bs (2^k)) = 2^k
      rw [applyBits_pow bs k hk',← getElem!_pos bs k hk',hk k hk']

end Gruppen2048.Chain.Two
