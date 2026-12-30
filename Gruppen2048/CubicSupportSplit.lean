module

public import Gruppen2048.CubicSupportTable

/-! Aufteilung großer Rangsummen auf mehrere Module. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Pairing Wide Wide.Three

variable (r n : ℕ) (K : Kern) (cs : List (List ℕ)) (us : List ℕ) (R : Rep)

/-- Teil einer Rangsumme: `l` Wörter ab `p` zur Klasse Nummer `j`. -/
def cellPart (j p l : ℕ) : ℕ :=
  (fun xs as c ws => ((List.range' p l).map fun z => quickSum (ones 42 66)
    (coeffPack prodTab places6 (transpose (r+n) (Three.columns r n as c (applyBits ws z)))) xs).sum)
    (terms R.ys K.ms) R.as (cs.getD j []) (R.wss.getD j [])

variable {r n K cs us R}

theorem part_join {j p l l' v v' : ℕ} (h : cellPart r n K cs R j p l = v)
    (h' : cellPart r n K cs R j (p+l) l' = v') : cellPart r n K cs R j p (l+l') = v+v' := by
  rw [← h,← h']
  unfold cellPart
  rw [← List.sum_append,← List.map_append,List.range'_append_1]

theorem part_step {j l l' L a b v : ℕ} (h : cellPart r n K cs R j 0 l = a)
    (h' : cellPart r n K cs R j l l' = b) (hL : l+l' = L) (hv : a+b = v) :
    cellPart r n K cs R j 0 L = v := by
  subst hL hv
  exact part_join h (by rw [Nat.zero_add]; exact h')

theorem zip_values {α : Type} (g : α → ℕ) (f : α → ℕ → ℕ) (xs : List α) (Ns : List ℕ)
    (h : xs.map g = Ns) : xs.map (fun x => f x (g x)) = (xs.zip Ns).map fun p => f p.1 p.2 := by
  subst h
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,ih]; rfl

theorem rep_cells (hu : us.length = cs.length) (hw : R.wss.length = cs.length) (Ns : List ℕ)
    (hN : Ns.length = cs.length)
    (h : ∀ j < cs.length, cellPart r n K cs R j 0 (2^(R.wss.getD j []).length) = Ns.getD j 0) :
    repVal r n places6 prodTab (ones 42 66) K cs us R =
      ((((cs.zip us).zip R.wss).zip Ns).map fun p =>
        p.1.1.2 * (2^(r*n) * p.2 / 2^p.1.2.length)).sum := by
  unfold repVal
  refine congrArg List.sum (zip_values
    (fun p : (List ℕ × ℕ) × List ℕ => cell r n places6 prodTab (ones 42 66) (terms R.ys K.ms) R.as p.1.1 p.2)
    (fun p N => p.1.2 * (2^(r*n) * N / 2^p.2.length)) _ Ns ?_)
  apply List.ext_getElem
  · simp [hu,hw,hN]
  intro j h1 h2
  have hj : j < cs.length := hN ▸ h2
  have hh := h j hj
  rw [List.getElem_map]
  simp only [List.getElem_zip]
  unfold cellPart at hh
  have e1 : cs.getD j [] = cs[j] := by simp [List.getD,hj]
  have e2 : R.wss.getD j [] = R.wss[j]'(hw ▸ hj) := by simp [List.getD,hw,hj]
  have e3 : Ns.getD j 0 = Ns[j] := by simp [List.getD,hN,hj]
  rw [e1,e2,e3] at hh
  rw [← hh]
  unfold cell
  rw [List.range_eq_range']

theorem sum_first {X : Rep} {Y : List Rep} {l a b : ℕ}
    (hl : (Cls.all r (gensOf K) X.cls).length = l)
    (ha : repVal r n places6 prodTab (ones 42 66) K cs us X = a)
    (hb : repSum r n places6 prodTab (ones 42 66) K cs us Y = b) :
    repSum r n places6 prodTab (ones 42 66) K cs us (X :: Y) = l * a + b := by
  rw [← hl,← ha,← hb]; rfl

theorem sum_step {A B : List Rep} {a b v : ℕ}
    (ha : repSum r n places6 prodTab (ones 42 66) K cs us A = a)
    (hb : repSum r n places6 prodTab (ones 42 66) K cs us B = b) (hv : a+b = v) :
    repSum r n places6 prodTab (ones 42 66) K cs us (A ++ B) = v := by
  rw [← hv,← ha,← hb]
  unfold repSum
  rw [List.map_append,List.sum_append]

#print axioms rep_cells

end Gruppen2048.Binary.Third.Support
