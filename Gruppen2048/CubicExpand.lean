module

public import Gruppen2048.CubicBase

/-! Entwicklung triadditiver Abbildungen nach den Einheitsvektoren.
Über dem Zweierkörper ist jede additive Abbildung bereits linear. Eine
triadditive Abbildung ist daher durch ihre Werte auf den Tripeln von
Einheitsvektoren festgelegt und eine Summe elementarer Monome. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d h : ℕ}

/-- Jeder Skalar des Zweierkörpers ist null oder eins. -/
theorem scalar_cases : ∀ t : F, t = 0 ∨ t = 1 := by decide

/-! ### Additive Abbildungen in einem Argument -/

/-- Eine additive Abbildung bildet null auf null ab. -/
theorem additive_zero {g : Vec d → Vec h} (hg : ∀ x y, g (x+y) = g x + g y) :
    g 0 = 0 := by
  calc
    g 0 = g (0+0) := by rw [add_zero]
    _ = g 0 + g 0 := hg 0 0
    _ = 0 := twice _

/-- Additivität liefert über dem Zweierkörper die Verträglichkeit mit Skalaren. -/
theorem additive_smul {g : Vec d → Vec h} (hg : ∀ x y, g (x+y) = g x + g y)
    (t : F) (x : Vec d) : g (t • x) = t • g x := by
  rcases scalar_cases t with ht | ht
  · subst ht
    simp only [zero_smul, additive_zero hg]
  · subst ht
    simp only [one_smul]

/-- Eine additive Abbildung vertauscht mit endlichen Linearkombinationen
der Einheitsvektoren. -/
theorem additive_sum {g : Vec d → Vec h} (hg : ∀ x y, g (x+y) = g x + g y)
    (x : Vec d) (s : Finset (Fin d)) :
    g (∑ i ∈ s, x i • unit i) = ∑ i ∈ s, x i • g (unit i) := by
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty, additive_zero hg]
  · intro i t hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hg (x i • unit i) _,
      additive_smul hg (x i) (unit i), ih]

/-- Entwicklung einer additiven Abbildung nach den Einheitsvektoren. -/
theorem additive_expand {g : Vec d → Vec h} (hg : ∀ x y, g (x+y) = g x + g y)
    (x : Vec d) : g x = ∑ i : Fin d, x i • g (unit i) :=
  (congrArg g (vec_units x).symm).trans (additive_sum hg x Finset.univ)

/-! ### Entwicklung in den einzelnen Argumenten -/

/-- Entwicklung im ersten Argument. -/
theorem IsTri.expand_left {f : Cubic d h} (hf : IsTri f) (x y z : Vec d) :
    f x y z = ∑ i : Fin d, x i • f (unit i) y z :=
  additive_expand (g := fun a => f a y z) (fun a b => hf.left a b y z) x

/-- Entwicklung im zweiten Argument. -/
theorem IsTri.expand_mid {f : Cubic d h} (hf : IsTri f) (x y z : Vec d) :
    f x y z = ∑ j : Fin d, y j • f x (unit j) z :=
  additive_expand (g := fun a => f x a z) (fun a b => hf.mid x a b z) y

/-- Entwicklung im dritten Argument. -/
theorem IsTri.expand_right {f : Cubic d h} (hf : IsTri f) (x y z : Vec d) :
    f x y z = ∑ k : Fin d, z k • f x y (unit k) :=
  additive_expand (g := fun a => f x y a) (fun a b => hf.right x y a b) z

/-! ### Vollständige Entwicklung -/

/-- Punktweise Entwicklung einer triadditiven Abbildung in allen drei
Argumenten zugleich. -/
theorem IsTri.expand_apply {f : Cubic d h} (hf : IsTri f) (x y z : Vec d) :
    f x y z = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      (x i * y j * z k) • f (unit i) (unit j) (unit k) := by
  refine (hf.expand_left x y z).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf.expand_mid (unit i) y z, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hf.expand_right (unit i) (unit j) z, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_smul, mul_assoc]

/-- Jede triadditive Abbildung ist die Summe ihrer elementaren Monome. -/
theorem IsTri.expand {f : Cubic d h} (hf : IsTri f) :
    f = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      atom i j k (f (unit i) (unit j) (unit k)) := by
  funext x y z
  refine (hf.expand_apply x y z).trans ?_
  simp only [Finset.sum_apply, atom]

/-! ### Eindeutigkeit durch die Werte auf Einheitsvektoren -/

/-- Zwei triadditive Abbildungen mit gleichen Werten auf allen Tripeln von
Einheitsvektoren stimmen überein. -/
theorem IsTri.ext_units {f g : Cubic d h} (hf : IsTri f) (hg : IsTri g)
    (he : ∀ i j k, f (unit i) (unit j) (unit k) = g (unit i) (unit j) (unit k)) :
    f = g := by
  funext x y z
  refine (hf.expand_apply x y z).trans (Eq.trans ?_ (hg.expand_apply x y z).symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [he i j k]

/-- Eine triadditive Abbildung, die auf allen Tripeln von Einheitsvektoren
verschwindet, ist null. -/
theorem IsTri.ext_zero {f : Cubic d h} (hf : IsTri f)
    (h0 : ∀ i j k, f (unit i) (unit j) (unit k) = 0) : f = 0 := by
  funext x y z
  refine (hf.expand_apply x y z).trans ?_
  simp only [h0, smul_zero, Finset.sum_const_zero, Pi.zero_apply]

end Gruppen2048.Binary.Third
