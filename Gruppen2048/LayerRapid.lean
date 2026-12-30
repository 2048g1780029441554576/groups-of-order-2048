module

public import Gruppen2048.LayerBases
public import Gruppen2048.LayerPilot

/-! Strukturell rekursive Auswertung der Koeffizienten, einschließlich
der oberen Dreiecksmatrix und der expliziten Steigung. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Pairing Probe Start

variable {d e h k n l m : ℕ} {M : Type} [AddCommMonoid M] [Module F M]

def linSum : {n : ℕ} → (Fin n → M) → Vec n → M
  | 0, _, _ => 0
  | _+1, f, x => x 0 • f 0 + linSum (Fin.tail f) (Fin.tail x)

theorem linSum_eq (f : Fin n → M) (x : Vec n) : linSum f x = combine f x := by
  induction n with
  | zero => simp [linSum,combine]
  | succ n ih =>
    rw [linSum,ih]
    change _ = ∑ i, x i • f i
    rw [Fin.sum_univ_succ]
    rfl

namespace Eval

def linRead (m : ℕ) (xs : List ℕ) (x : Vec n) :=
  linSum (fun i : Fin n => col m xs i.val) x

def quadRead (m : ℕ) : List (List ℕ) → (n : ℕ) → Vec n → Vec m
  | [], _, _ => 0
  | _::_, 0, _ => 0
  | u::rs, n+1, x => x 0 • linRead m u (Fin.tail x) + quadRead m rs n (Fin.tail x)

def testCode (c : Code) (x : Vec c.cols.length) : Prop :=
  ∀ i, (linRead c.m c.cols x + quadRead c.m c.rows _ x) i = unpack c.m c.b i

theorem quadRead_eq (rs : List (List ℕ)) (x : Vec n) :
    quadRead m rs n x = quadratic m rs n x := by
  induction rs generalizing n with
  | nil => rfl
  | cons u rs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [quadRead,quadratic,ih,linRead,linSum_eq]
      rfl

theorem testCode_iff (c : Code) (x : Vec c.cols.length) : Holds c x ↔ testCode c x := by
  rw [testCode,← funext_iff,linRead,linSum_eq,quadRead_eq]
  rfl

end Eval

namespace Probe

variable {A : Datum d e h} {r : Next A k} {s t : ℕ}
    (cs : Fin n → Column d e h k) (us : Fin l → Params d e h k)

def slopeRead (x : Vec n) (y : Vec l) (v : Vec d) : Vec k :=
  let p := linSum (fun i => (cs i).val) x
  let u := linSum us y
  p.2.1 (u.1 v) + p.2.2 v (u.1 v) +
    u.2.2 (linSum (fun i => Sparse.ev (cs i).rows v v) x)

theorem diagSum (x : Vec n) (v : Vec d) :
    diag (frees cs x).1 v = linSum (fun i => Sparse.ev (cs i).rows v v) x := by
  rw [linSum_eq]
  change diag (∑ i, x i • (cs i).val).1 v = ∑ i, x i • Sparse.ev (cs i).rows v v
  simp only [Prod.fst_sum,Prod.smul_fst]
  have hs (I : Finset (Fin n)) :
      diag (∑ i ∈ I, x i • (cs i).val.1) v = ∑ i ∈ I, x i • Sparse.ev (cs i).rows v v := by
    induction I using Finset.induction_on with
    | empty => simp [diag_zero]
    | insert i I hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,diag_add,ih]
      rcases scalar_cases (x i) with h|h
      · simp [h,diag_zero]
      · simp [h,diag,Column.eval]
  exact hs _

theorem slopeRead_eq (b : BasisTest r (frees cs) (combine us) s t)
    (x : Vec n) (y : Vec l) :
    slopeRead cs us x y = slopeAt (b.lowerAt x) (combine us y).1 (combine us y).2.2 := by
  funext v
  simp only [slopeRead,linSum_eq,slopeAt,BasisTest.lowerAt,diagSum]
  rfl

end Probe
end Gruppen2048.Binary.Fourth.Layer
