module
public import Gruppen2048.FlatLChange

/-! Die Korrektur des Schnitts ändert das Argument der quadratischen Form. -/
@[expose] public section
namespace Gruppen2048.Flat.L

open Binary
variable {d : ℕ}

def bool (x : F) : Bool := decide (x ≠ 0)
def field (b : Bool) : F := if b then 1 else 0
@[simp] theorem to_bool (b : Bool) : bool (field b) = b := by cases b <;> simp [bool,field]
@[simp] theorem to_field (x : F) : field (bool x) = x := by
  rcases casesF x with rfl|rfl <;> simp [bool,field]
theorem bool_inj : Function.Injective bool := Function.LeftInverse.injective to_field

theorem bool_add (x y : F) : bool (x+y) = (bool x ^^ bool y) := by
  rcases casesF x with rfl|rfl <;> rcases casesF y with rfl|rfl <;> simp [bool,twice]
theorem bool_mul (x y : F) : bool (x*y) = (bool x && bool y) := by
  simp [bool,mul_eq_zero]

namespace Data
variable {a : Data d} {m : Move} {y : Vec d}

def rearg (a : Data d) (y x : Vec d) := x + if cval a.i (a.t x) then y else 0

theorem formula (a : Data d) (x y : Vec d) :
    a.qval (a.rearg y x) = (a.qval x ^^ (cval a.i (a.t x) &&
      (a.qval y ^^ a.col x y ^^ a.col y x))) := by
  unfold rearg
  cases cval a.i (a.t x)
  · simp
  have he : Factor.level a.q (x+y) (x+y) =
      Factor.level a.q x x + (Factor.level a.q y y + Factor.level a.q x y + Factor.level a.q y x) := by
    simp only [Factor.level,bil,Pi.add_apply,add_mul,mul_add,add_smul,Finset.sum_add_distrib,map_add]
    abel
  simp only [ite_true,Bool.true_and]
  change bool (Factor.level a.q (x+y) (x+y)) = _
  rw [he,bool_add,bool_add,bool_add]
  rfl

namespace Swap
variable (b : Swap a m y (dest a.i m)) [LayerFacts] [MoveFacts]

theorem corrected (x : Vec d) {h : K a.i}
    (hh : localCheck a.i m (a.t x) (a.qval y) (a.col x y) (a.col y x) h) :
    let s : a.M := ⟨h,x⟩
    let t := image a.i m (a.t x)
    Runs b.c.map s t ∧ s*s =
      b.c.map (alter (corr (dest a.i m) t t) (a.qval (a.rearg y x) ^^ sh a.i m (a.t x))) := by
  obtain ⟨ho,hw,hz,hq⟩ := hh
  obtain ⟨hw',hz',hc'⟩ := words_ok (dest a.i m) (image a.i m (a.t x))
  dsimp only
  constructor
  · apply runs_of
    · rw [mul_inv_eq_iff_eq_mul,b.c.map_w,b.hw,b.read _ hw']
      apply Factor.Model.ext
      · rw [a.left_j,a.right_j]
        exact hw
      · change x + 0 = 0 + x
        rw [add_zero,zero_add]
    · rw [mul_inv_eq_iff_eq_mul,← inv_mul_cancel_right (act (image a.i m (a.t x)) (z : K (dest a.i m))) z,
        map_mul,b.read _ hz',b.c.map_z,b.hz,mul_assoc]
      apply Factor.Model.ext
      · rw [a.prod,a.left_j,a.prod]
        simp only [newZ,b.hy]
        exact hz
      · change x+y = 0+(y+x)
        rw [zero_add,add_comm]
  · rw [a.sq,a.formula]
    dsimp only
    rw [hq,alter_add]
    have he (s c q : Bool) : (s ^^ c ^^ q) = (q ^^ c ^^ s) := by
      cases s <;> cases c <;> cases q <;> rfl
    rw [he]
    unfold alter
    split
    · rw [map_mul,map_mul,b.map_V,b.read _ hc']
    exact (b.read _ hc').symm

theorem choose_s (x : Vec d) : ∃ s : a.M, (x = 0 → s = 1) ∧ s.v = x ∧ oddZ s.a = false ∧
    Runs b.c.map s (image a.i m (a.t x)) ∧ s*s =
      b.c.map (alter (corr (dest a.i m) (image a.i m (a.t x)) (image a.i m (a.t x)))
        (a.qval (a.rearg y x) ^^ sh a.i m (a.t x))) := by
  by_cases hx : x = 0
  · subst x
    obtain ⟨_,_,_,_,hs,hi,_⟩ := (MoveFacts.verified _ _).2 b.ok
    refine ⟨1,fun _ => rfl,rfl,o1 _,?_,?_⟩
    · intro k
      rw [a.ht.zero,hi,(neutral _ _).2,one_mul,mul_one]
    have hz : ∀ i, cval i 0 = false := by decide +kernel
    rw [rearg,a.ht.zero,hz,ite_eq_right (by decide : false ≠ true),add_zero,a.q_zero,hs,hi,(corr_one _ _).1]
    simp [alter]
  have hc := (MoveFacts.verified _ _).1 b.ok (a.t x) (a.ht.bound x)
    (a.qval y) (a.col x y) (a.col y x)
  rcases hc with h|h
  · exact ⟨⟨_,x⟩,fun e => (hx e).elim,rfl,h.1,b.corrected x h⟩
  exact ⟨⟨_,x⟩,fun e => (hx e).elim,rfl,h.1,b.corrected x h⟩

end Swap
end Data
end Gruppen2048.Flat.L
