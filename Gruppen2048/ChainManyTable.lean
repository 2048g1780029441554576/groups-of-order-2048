module

public import Gruppen2048.ChainManyPlan

/-! # Zeilen der Tabelle aus geprüften Wäldern -/

@[expose] public section

namespace Gruppen2048.Chain.Many

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold Gruppen2048.Chain.Cell

variable {d k m : ℕ}

/-- Gewichtete Summe: Bahnenlänge mal Wert. -/
def dot : List (ℕ × Forest.Tr) → List ℤ → ℤ
  | r::rs, v::vs => ((Forest.size r.2 + 1 : ℕ) : ℤ) * v + dot rs vs
  | _, _ => 0

theorem dot_ok (f : ℕ → ℤ) : ∀ (ts : List (ℕ × Forest.Tr)) (vs : List ℤ), (ts.map Prod.fst).map f = vs →
    (ts.map fun r => ((Forest.size r.2 + 1 : ℕ) : ℤ) * f r.1).sum = dot ts vs
  | [], _, h => by rw [← h]; rfl
  | r::ts, vs, h => by
    rw [← h]
    change _ + (ts.map fun r => ((Forest.size r.2 + 1 : ℕ) : ℤ) * f r.1).sum = _ + dot ts ((ts.map Prod.fst).map f)
    rw [dot_ok f ts _ rfl]

theorem map_cons_eq {f : ℕ → ℤ} {x : ℕ} {xs : List ℕ} {v : ℤ} {vs : List ℤ} (h : f x = v) (hs : xs.map f = vs) :
    (x::xs).map f = v::vs := by rw [List.map_cons,h,hs]

theorem map_append_eq {f : ℕ → ℤ} {xs ys : List ℕ} {vs ws : List ℤ} (h : xs.map f = vs) (hs : ys.map f = ws) :
    (xs++ys).map f = vs++ws := by rw [List.map_append,h,hs]

/-- Der Wert eines Labels zum Schlüssel x. -/
def labelValue (d m k : ℕ) (ps : Places) (gs as : List ℕ) (ls : List (List ℕ × ℤ)) (x z : ℕ) : ℤ :=
  worthCell d m k ps (tests d) gs (coeffWords ps gs) as ls (x / 2^d) (x % 2^d) (digits d k z)

def frameCheck (d k : ℕ) (px gs as : List ℕ) : Bool :=
  decide (GoodMatrix d px) && (dualCheck d px gs && decide (GoodMatrix k as))

def rowCheck (d k : ℕ) (px gs as : List ℕ) (x : ℕ) (rs : List Motion) (ts : List (ℕ × Forest.Tr)) : Bool :=
  (linePairs d gs).contains (x / 2^d,x % 2^d) && (rs.all (motionOk d k px as) && (rs.all (holds (x / 2^d) (x % 2^d)) &&
    Forest.check (fun i z => moveLabel d k (rs[i]!).2.1 (rs[i]!).2.2 z) rs.length ts (labelList d k gs as)))

theorem row_value {ps : Places} {px gs as : List ℕ} {ls : List (List ℕ × ℤ)} (hp : GoodPlaces d m ps)
    (hf : frameCheck d k px gs as = true) (hs : Sieve (decode k as) ls) {x : ℕ} {rs : List Motion} {ts : List (ℕ × Forest.Tr)}
    (hc : rowCheck d k px gs as x rs ts = true) {vs : List ℤ} (hv : (ts.map Prod.fst).map (labelValue d m k ps gs as ls x) = vs)
    {v : ℤ} (hd : dot ts vs = v) : keySum d m k ps gs as ls x = v := by
  simp only [frameCheck,Bool.and_eq_true] at hf
  simp only [rowCheck,Bool.and_eq_true] at hc
  have e1 := decode_encodes (of_decide_eq_true hf.1)
  have h := key_value hp e1 (dualCheck_ok e1 hf.2.1) (decode_encodes (of_decide_eq_true hf.2.2)) hs (x / 2^d) (x % 2^d)
    (List.contains_iff_mem.mp hc.1) rs hc.2.1 hc.2.2.1 ts hc.2.2.2
  rw [mul_comm,Nat.div_add_mod] at h
  rw [h,← hd]
  exact dot_ok (labelValue d m k ps gs as ls x) ts vs hv

/-- Der Beitrag eines Paares aus den Werten der Schlüsselbahnen. -/
theorem part_table {ps : Places} {px gs as : List ℕ} {ls : List (List ℕ × ℤ)} (hp : GoodPlaces d m ps)
    (hf : frameCheck d k px gs as = true) (hs : Sieve (decode k as) ls) {rs : List (List ℕ × List ℕ)} {ts : List (ℕ × Forest.Tr)}
    (hr : rs.all (driftOk d px) = true)
    (hc : Forest.check (fun i x => keyMove d (rs[i]!).2 x) rs.length ts (keyList d gs) = true)
    {xs : List ℕ} (hx : ts.map Prod.fst = xs) {vs : List ℤ} (hv : xs.map (keySum d m k ps gs as ls) = vs)
    {v : ℕ} (hd : 2 * dot ts vs = 2^k * v) : part (decode d px) (decode k as) = v := by
  have hf' := hf
  simp only [frameCheck,Bool.and_eq_true] at hf
  have e1 := decode_encodes (of_decide_eq_true hf.1)
  have e3 := decode_encodes (of_decide_eq_true hf.2.2)
  refine part_ok hp e1 hf.2.1 e3 hs ?_ hd
  rw [key_orbits hp e1 (dualCheck_ok e1 hf.2.1) e3 hs rs hr ts hc]
  exact dot_ok _ ts vs (by rw [hx]; exact hv)

end Gruppen2048.Chain.Many
