module

public import Gruppen2048.QuarticFlatJointLabelTable

/-! Combining numerical label sums with a checked list of conjugacy classes. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

open Third.Pairing

variable {i : Fin d} {z : ℕ} {gs as : List ℕ}

variable {m : ℕ} {ps : Places} {f f' : Flags g r} {js js' : List ℕ}
    {J J' : Submodule F (Covec d)}

def LabelScore (d r k : ℕ) (gs : List ℕ) (c : ℕ) (js as : List ℕ) (n : ℕ) :=
  ∀ (g : BasisChange d) (f : Flags g r) (K : BasisChange k),
    DualColumns g gs → covecCode f.val.1 = c → Span (Code.coordinates d) (factorSpace f) js →
    Encodes (Code.dual K) as → labels g f.val.1 f.val.2 K = n

theorem label_score (hp : GoodPlaces d m ps) {c n : ℕ} {pos neg : List TestWord}
    (hs : checkSieve k as pos neg = true) (plan : Plan)
    (h : plan.check d r k c gs js as = true)
    {xs vs : List ℕ} (ht : plan.trees.map Prod.fst = xs)
    (hv : Batch d m r k ps gs c js as pos neg xs vs)
    (hn : 2^k * total plan.trees vs = n) : LabelScore d r k gs c js as n := by
  intro g f K hg hC hj ha
  subst c
  exact (table_value hp hg hj ha hs plan h ht hv).trans hn

def massDot : List ℕ → List ℕ → ℕ
  | w :: ws, v :: vs => w*v + massDot ws vs
  | _, _ => 0

noncomputable def radicalSum (g : BasisChange d) (C : Covec d) (X : Floor d r) (k : ℕ) :=
  tally (fun K : BasisChange k => labels g C X K)

def ClassScore (d r k : ℕ) (gs : List ℕ) (c : ℕ) (js : List ℕ) (n : ℕ) :=
  ∀ (g : BasisChange d) (f : Flags g r),
    DualColumns g gs → covecCode f.val.1 = c → Span (Code.coordinates d) (factorSpace f) js →
    radicalSum g f.val.1 f.val.2 k = n

theorem class_score {c n : ℕ} {ms : List (List ℕ)} {ws vs : List ℕ}
    (hr : ClassList (representatives k ms ws)) (hm : ∀ a ∈ ms, GoodMatrix k a)
    (h : List.Forall₂ (LabelScore d r k gs c js) ms vs)
    (hn : massDot ws vs = n) : ClassScore d r k gs c js n := by
  intro g f hg hc hj
  let L (a : List ℕ) := labels g f.val.1 f.val.2 ((Code.contra k).symm (decode k a))
  have he (K : BasisChange k) (a : List ℕ) (ha : a ∈ ms) (hK : Encodes (Code.dual K) a) :
      labels g f.val.1 f.val.2 K = L a := by
    have hu : Code.dual K = decode k a := by
      apply LinearEquiv.ext
      intro x
      obtain ⟨i,rfl⟩ := (unpack_bijective k).surjective x
      exact (hK.apply i.val).symm.trans ((decode_encodes (hm a ha)).apply i.val)
    unfold L
    rw [← hu]
    exact congrArg (labels g f.val.1 f.val.2) ((Code.contra k).symm_apply_apply K).symm
  rw [radicalSum,labels_table f.property.2.1 _ hr hm L he,← hn]
  clear he hr hn
  induction h generalizing ws with
  | nil => cases ws <;> rfl
  | @cons a v ms vs hx _ ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      have hv : L a = v := hx g f _ hg hc hj (encodes_dual (Code.dual_columns
        (decode_encodes (hm a List.mem_cons_self))))
      rw [List.zip_cons_cons,List.map_cons,List.sum_cons,massDot,hv,
        ih (ws := ws) (fun a h => hm a (List.mem_cons_of_mem _ h))]

end Gruppen2048.Binary.Fourth.Flat.Joint
