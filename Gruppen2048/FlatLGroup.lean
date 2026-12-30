module
public import Gruppen2048.FlatLTriangles
public import Gruppen2048.FlatLAll
public import Gruppen2048.FlatLBase

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

open Binary
variable {i : I} {d : ℕ}

theorem assoc (x y z : K i) : (x*y)*z = x*(y*z) := by
  induction z using ind generalizing x y with
  | h => rw [(basic i _).2.1,(basic i _).2.1]
  | step a ih k => rw [← tri,← tri,← tri,ih]

instance : Group (K i) where
  mul_assoc := assoc
  one_mul x := (basic i x).1
  mul_one x := (basic i x).2.1
  inv_mul_cancel x := (basic i x).2.2

theorem act_mul (a : U) (x y : K i) : act a (x*y) = act a x * act a y := by
  induction y using ind with
  | h => rw [show act a (1 : K i) = 1 from act_one _ _,mul_one,mul_one]
  | step t ih k => rw [← mul_assoc,validRight i,validRight i,ih,mul_assoc]


theorem cross (x y : U) (hx : x.val < dimN i) (hy : y.val < dimN i) (a : K i) :
    act x (act y a)*corr i x y = corr i x y * act (add x y) a := by
  induction a using ind with
  | h => simp [act,act_one]
  | step t ih k =>
    rw [act_mul,act_mul,act_mul,mul_assoc,validCross i _ _ _ hx hy,← mul_assoc,ih,mul_assoc]

theorem square_act (x : U) (a : K i) :
    act x (act x a)*corr i x x = corr i x x * a := by
  induction a using ind with
  | h => simp [act,act_one]
  | step t ih k =>
    rw [act_mul,act_mul,mul_assoc,tag_self,← mul_assoc,ih,mul_assoc]
noncomputable def action (i : I) (a : U) : MulAut (K i) where
  toEquiv := Equiv.ofBijective (act a) ((Nat.bijective_iff_injective_and_card _).mpr ⟨by
    intro x y he
    have hh := square_act a x
    rw [he,square_act] at hh
    exact (mul_left_cancel hh).symm,rfl⟩)
  map_mul' := act_mul a

def bitV (i : I) (x : F) : K i := if x = 0 then 1 else v

theorem bitV_one (i) : bitV i 1 = v := by simp [bitV]

def centerBit (i : I) : Centre (K i) where
  bit := bitV i
  zero := by simp [bitV]
  plus := by
    intro x y
    rcases casesF x with rfl|rfl <;> rcases casesF y with rfl|rfl <;>
      simp [twice,bitV,(v_prop i).2]
  inj := by
    intro x y
    rcases casesF x with rfl|rfl <;> rcases casesF y with rfl|rfl <;>
      simp [bitV,(v_prop i).1,Ne.symm (v_prop i).1]
  central x a := by
    unfold bitV
    split
    · exact Commute.one_left _
    exact (validCenter i a).1
  full a h := by
    rcases (validCenter i a).2 (h w).eq (h z).eq with rfl|rfl
    · exact ⟨0,by simp [bitV]⟩
    exact ⟨1,bitV_one _⟩


structure LabelsOk (i : I) (t : Vec d → U) : Prop where
  zero : t 0 = 0
  plus : ∀ x y, t (x+y) = add (t x) (t y)
  bound : ∀ x, (t x).val < dimN i

variable {t : Vec d → U}

noncomputable def factor (h : LabelsOk i t) : Factor (action i ∘ t) where
  f x y := corr i (t x) (t y)
  left x := by rw [h.zero]; exact (corr_one _ _).2
  right x := by rw [h.zero]; exact (corr_one _ _).1
  cross x y a := by simp only [Function.comp_apply,h.plus]; exact cross _ _ (h.bound x) (h.bound y) _
  assoc x y z := by
    rw [h.plus,h.plus]
    exact validLevels i _ _ _ (h.bound x) (h.bound y) (h.bound z)

end Gruppen2048.Flat.L
