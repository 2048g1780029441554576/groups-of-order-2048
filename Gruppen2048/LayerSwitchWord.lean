module

public import Gruppen2048.LayerSwitchView
public import Gruppen2048.CubicSupportScore

/-! Die Marke ist die Tabelle der zusammengesetzten skalaren Abbildungen
TS, TB, CS, CB. Auf dieser Tabelle wird der Elternwechsel geprüft. -/

@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch

open Third Third.Wide Third.Pairing Third.Support Orb Root

variable {d e h : ℕ} {s : Family d e}

def column (m : Tensor s) : ℕ → solveSpace s
  | 0 => m.t
  | i+1 => m.c (unpack d (2^i))

def probe (m : Tensor s) (i j k : ℕ) :=
  if j = 0 then (column m i).val.1 (unpack e (2^k))
  else (column m i).val.2 (unpack d (2^(j-1))) (unpack e (2^k))

theorem probe_ext {m n : Tensor s}
    (ht : ∀ i < d+1, ∀ j < d+1, ∀ k < e, probe m i j k = probe n i j k) : m = n := by
  have hc (i) (hi : i < d+1) : column m i = column n i := by
    refine Subtype.ext (Prod.ext (lift_hom_ext fun k => ?_)
      (lift_hom_ext fun j => lift_hom_ext fun k => ?_))
    · simpa only [probe,↓reduceIte,deltaWords_unpack_pow k,Interval.unit_single_id] using
        ht i hi 0 (Nat.succ_pos d) k.val k.isLt
    · simpa only [probe,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
        deltaWords_unpack_pow k,deltaWords_unpack_pow j,Interval.unit_single_id] using
        ht i hi (j.val+1) (Nat.succ_lt_succ j.isLt) k.val k.isLt
  have he : m.c = n.c := by
    apply lift_hom_ext
    intro i
    simpa only [column,deltaWords_unpack_pow i,Interval.unit_single_id] using
      hc (i.val+1) (Nat.succ_lt_succ i.isLt)
  exact congrArg₂ Tensor.mk (show m.t = n.t from hc 0 (Nat.succ_pos d)) he

structure Word where
  low : Wire
  high : Wire

namespace Word

def Fits (w : Word) (r : Frame d e h 1) :=
  w.low.Fits r.1.S r.1.B ∧ w.high.Fits r.2.T r.2.C

def term (w : Word) (p q : ℕ → ℕ) (i j k : ℕ) : ℕ :=
  let v := if j = 0 then applyBits w.low.sq (q (2^k))
    else bil2 w.low.act (p (2^(j-1))) (q (2^k))
  if i = 0 then applyBits w.high.sq v else bil2 w.high.act (p (2^(i-1))) v

def test (d e : ℕ) (u v : Word) (x : PQ) :=
  (List.range (d+1)).all fun i => (List.range (d+1)).all fun j =>
    (List.range e).all fun k =>
      (u.term id id i j k).testBit 0 == (v.term (applyBits x.1) (applyBits x.2) i j k).testBit 0

variable {r : Frame d e h 1} {w : Word}

theorem run (hw : w.Fits r) (P : First d) (Q : First e)
    (hq : ∀ x, Q (quad s x) = quad r.1.s (P x))
    (p q : ℕ → ℕ) (hp : ∀ i, unpack d (p i) = P (unpack d i))
    (hq' : ∀ i, unpack e (q i) = Q (unpack e i)) (i j k : ℕ) :
    unpack 1 (w.term p q i j k) =
      probe (Tensor.pull P Q hq (view r).val) i j k := by
  cases i <;> cases j <;>
    simp only [term,probe,column,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
      hw.2.sq.apply,hw.2.act.apply,hw.1.sq.apply,hw.1.act.apply,hp,hq']
  · exact (Tensor.row_S r.1 r.2.T _).symm
  · exact (Tensor.row_B r.1 r.2.T _ _).symm
  · exact (Tensor.row_S r.1 (r.2.C _) _).symm
  · exact (Tensor.row_B r.1 (r.2.C _) _ _).symm

theorem bit_iff (a b : ℕ) : a.testBit 0 = b.testBit 0 ↔ unpack 1 a = unpack 1 b := by
  have ht : (0 : F) ≠ 1 := zero_ne_one
  constructor
  · intro he
    funext i
    rw [Subsingleton.elim i 0]
    simp [unpack,he]
  · intro he
    have hh := congrFun he 0
    cases ha : a.testBit 0 <;> cases hb : b.testBit 0 <;> simp_all [unpack]

theorem test_iff {a b : Frame d e h 1} {u v : Word} (hu : u.Fits a) (hv : v.Fits b)
    {x : PQ} (P : First d) (Q : First e)
    (hp : Encodes P x.1) (hq : Encodes Q x.2)
    (he : ∀ z, Q (quad a.1.s z) = quad b.1.s (P z)) :
    test d e u v x = true ↔ Tensor.pull P Q he (view b).val = (view a).val := by
  have left (i j k) : unpack 1 (term u id id i j k) = probe (view a).val i j k :=
    run hu 1 1 (s := a.1.s) (fun _ => rfl) id id (fun _ => rfl) (fun _ => rfl) i j k
  have right := run hv P Q he (applyBits x.1) (applyBits x.2) hp.apply hq.apply
  simp only [test,List.all_eq_true,List.mem_range,beq_iff_eq,bit_iff,left,right]
  exact ⟨fun h => (probe_ext h).symm,fun h _ _ _ _ _ _ => by rw [h]⟩

#print axioms probe_ext
#print axioms run
#print axioms test_iff
end Word
end Gruppen2048.Binary.Fourth.Layer.Switch
