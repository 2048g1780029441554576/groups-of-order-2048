module
public import Gruppen2048.FlatLStandard

@[expose] public section
namespace Gruppen2048.Flat.L
open Binary
set_option maxHeartbeats 2000000
set_option Elab.async false

open Mask
inductive Instr where
  | s (i j : D) (hne : i ≠ j)
  | t (k : Pos)
  deriving DecidableEq

abbrev Script := List Instr

def codes : Script → Word
  | [] => []
  | .s i j _ :: w => shear 4 i.val j.val ++ codes w
  | .t k :: w => (k.val,10) :: codes w

def substL : Script → Lin4
  | [] => LinearEquiv.refl _ _
  | .s i j h :: w => (substL w).trans (transv i j h)
  | .t _ :: w => substL w

def substB : Script → (D → Bool) → D → Bool
  | [], f => f
  | .s i j _ :: w, f => shearBits i j (substB w f)
  | .t _ :: w, f => substB w f

def offset : Script → (D → Bool) → Bool
  | [], _ => false
  | .s _ _ _ :: w, f => offset w f
  | .t k :: w, f => mons (substB w f) k ^^ offset w f

theorem subst_ok (w : Script) (x : X) :
    substB w (bool ∘ x) = bool ∘ (substL w x) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    cases g with
    | t _ => exact ih
    | s i j h =>
      rw [substB,ih,substL,LinearEquiv.trans_apply]
      funext k
      simp only [shearBits,Function.comp_apply,transv_apply,bool_add]
      split <;> simp [bool]

theorem append_code (u v : Word) (a : Bits) :
    Mask.act 10 (u ++ v) a = Mask.act 10 v (Mask.act 10 u a) := by
  induction u generalizing a with
  | nil => rfl
  | cons g u ih => rw [List.cons_append,Mask.act,Mask.act,ih]

theorem script_act (w : Script) (a : Bits) (x : X) :
    valQ (form (Mask.act 10 (codes w) a)) x =
      (valQ (form a) (substL w x) ^^ offset w (bool ∘ x)) := by
  induction w generalizing a with
  | nil => rw [offset,Bool.xor_false]; rfl
  | cons g w ih =>
    cases g with
    | s i j h =>
      rw [codes,append_code,ih,act_shear _ h,substL,offset]
      rfl
    | t k =>
      rw [codes,substL,offset,subst_ok]
      change valQ (form (Mask.act 10 (codes w) (Mask.act 10 [(k.val,10)] a))) x = _
      rw [ih,act_toggle,Bool.xor_assoc]
      rfl

def extras (k : Typ) : List Script :=
  let ab := Instr.s 0 1 (by decide)
  let ac := Instr.s 0 2 (by decide)
  let ba := Instr.s 1 0 (by decide)
  let bc := Instr.s 1 2 (by decide)
  let cb := Instr.s 2 1 (by decide)
  match k.val with
  | 1 => [[.t 0]]
  | 3 => [[.t 2]]
  | 4 => [[ab]]
  | 6 => [[ab,ba,ab,.t 0,.t 2]]
  | 7 => [[ab,ba,ab,.t 0,.t 1,.t 2]]
  | 8 => [[ba,.t 0]]
  | 9 => [[ab,ac,.t 2],[bc,cb,bc,.t 1,.t 3],[bc,ab,cb,bc,.t 1,.t 3,.t 5]]
  | 10 => [[cb,.t 1]]
  | _ => []

def Matches (c : Row) (s : Node) (w : Script) : Prop :=
  ∀ n : B4, let f := bits4 n
    ; let v := take3 (substB w f)
    ; tab s v = tab (start c) (take3 f) ∧ shift s v = offset w f

instance (c s w) : Decidable (Matches c s w) := by unfold Matches; infer_instance

theorem Matches.ok {c : Row} {s : Node} {w : Script} (h : Matches c s w) (x : X) :
    std s (substL w x) = std (start c) x ∧ shift s (pfx (substL w x)) = offset w (bool ∘ x) := by
  let f := bool ∘ x
  have he := h (pack4 (f 0) (f 1) (f 2) (f 3))
  simp only [packed f, f,subst_ok] at he
  exact he

end Gruppen2048.Flat.L
