module
public import Gruppen2048.FlatSMaps
public import Gruppen2048.FlatSTri1
public import Gruppen2048.FlatSTri2
public import Gruppen2048.FlatSTri3

@[expose] public section
namespace Gruppen2048.Flat.S

open Binary
variable {i : I} {d : ℕ}

theorem tri (i : I) : Triangle i := by
  fin_cases i
  · exact pilot
  · exact tri1
  · exact tri2
  · exact tri3

instance : Group (K i) where
  mul_assoc := assoc (tri i)
  one_mul x := (basic i x).1
  mul_one x := (basic i x).2.1
  inv_mul_cancel x := (basic i x).2.2

theorem act_mul (a : U) (x y : K i) : act a (x*y) = act a x * act a y := by
  induction y using ind with
  | h => rw [act_one,mul_one,mul_one]
  | step t ih k => rw [← mul_assoc,act_right,act_right,ih,mul_assoc]

theorem cross (x y : U) (a : K i) :
    act x (act y a)*corr i x y = corr i x y * act (add x y) a := by
  induction a using ind with
  | h => rw [act_one,act_one,act_one,mul_one,one_mul]
  | step t ih k =>
    rw [act_mul,act_mul,act_mul,mul_assoc,corr_right,← mul_assoc,ih,mul_assoc]

theorem add_self : ∀ a, add a a = 0 := by decide +kernel

noncomputable def action (i : I) (a : U) : MulAut (K i) where
  toEquiv := Equiv.ofBijective (act a) ((Nat.bijective_iff_injective_and_card _).mpr ⟨by
    intro x y he
    have hh := cross a a x
    rw [he,cross,add_self,neutral,neutral] at hh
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
    exact central i a
  full a h := by
    rcases center i a (h w).eq (h z).eq with rfl|rfl
    · exact ⟨0,by simp [bitV]⟩
    exact ⟨1,bitV_one _⟩

structure LabelsOk (i : I) (t : Vec d → U) : Prop where
  zero : t 0 = 0
  plus : ∀ x y, t (x+y) = add (t x) (t y)
  plane : ∃ b, ∀ x, ok i b (t x) = true

variable {t : Vec d → U}

noncomputable def factor (h : LabelsOk i t) : Factor (action i ∘ t) where
  f x y := corr i (t x) (t y)
  left x := by rw [h.zero]; exact (corr_one _ _).2
  right x := by rw [h.zero]; exact (corr_one _ _).1
  cross x y a := by simp only [Function.comp_apply,h.plus]; exact cross _ _ _
  assoc x y z := by
    obtain ⟨b,hb⟩ := h.plane
    rw [h.plus,h.plus]
    exact corr_assoc i b _ _ _ (hb x) (hb y) (hb z)

end Gruppen2048.Flat.S
