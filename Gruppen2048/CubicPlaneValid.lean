module

public import Gruppen2048.CubicPlaneForms

/-!
# Gültigkeit der Tensoren mit zweidimensionalem Träger

Die beiden Formen `pureTensor l g b` und `mixedTensor l g a b` erfüllen
das Tensorgesetz, und alle ihre linearen Bilder sind quadratische
Abbildungen. Voraussetzungen an die Linearformen werden nicht benötigt;
insbesondere dürfen `l` und `g` linear abhängig sein.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d : ℕ}

/-- Ausgewertete erste Komponente des reinen Tensors. -/
theorem pureTensor_fst_apply (l g b : Covec d) (u v : Vec d) :
    (pureTensor l g b u).1 v = (g u * b u) * l v + (l u * b u) * g v :=
  planeLaw_fst_apply l g (fun x => g x * b x) (fun x => l x * b x)
    (pureTensor l g b) (fun _ => rfl) u v

/-- Die skalare Komponente des reinen Tensors verschwindet. -/
theorem pureTensor_snd (l g b : Covec d) (u : Vec d) :
    (pureTensor l g b u).2 = 0 := rfl

/-- Der reine Tensor erfüllt das Tensorgesetz. -/
theorem pureTensor_law (l g b : Covec d) : tensorLaw (pureTensor l g b) := by
  intro x y
  change ((pureTensor l g b (x + y)).2 - (pureTensor l g b x).2
        - (pureTensor l g b y).2)
      + (((pureTensor l g b (x + y)).1 x - (pureTensor l g b x).1 x
        - (pureTensor l g b y).1 x) + (pureTensor l g b x).1 y) = 0
  rw [pureTensor_snd l g b (x + y), pureTensor_snd l g b x,
    pureTensor_snd l g b y,
    pureTensor_fst_apply l g b (x + y) x, pureTensor_fst_apply l g b x x,
    pureTensor_fst_apply l g b y x, pureTensor_fst_apply l g b x y,
    map_add g x y, map_add b x y, map_add l x y]
  -- Für `c = b` verschwindet die linke Seite der Produktidentität.
  have k := planeProduct_identity (l x) (g x) (b x) (b x)
    (l y) (g y) (b y) (b y)
  rw [planeScalar_add_self (b x), planeScalar_add_self (b y),
    mul_zero, mul_zero, add_zero] at k
  refine Eq.trans ?_ k.symm
  ring

/-- Ein Skalar und ein Vektor der Länge eins lassen sich vertauschen. -/
theorem pureTensor_scalar_swap (v : Vec 1) (s : F) :
    toField v • fromField s = s • v := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_comm (v 0) s

/-- Zerlegung des reinen Tensors nach den Richtungen `(l,0)` und `(g,0)`. -/
theorem pureTensor_split (l g b : Covec d) (x : Vec d) :
    pureTensor l g b x =
      (g x * b x) • ((l,0) : Target d) + (l x * b x) • ((g,0) : Target d) := by
  refine Prod.ext rfl ?_
  change (0 : F) = (g x * b x) * 0 + (l x * b x) * 0
  rw [mul_zero, mul_zero, add_zero]

/-- Jedes lineare Bild des reinen Tensors ist die quadratische Abbildung
einer Kombination von `productCol g b` und `productCol l b`. Die Skalare
sind die Werte an den Stellen `(l,0)` und `(g,0)`. -/
theorem pureTensor_factor (l g b : Covec d) (U : Target d →ₗ[F] Vec 1)
    (x : Vec d) :
    diag (toField (U ((l,0) : Target d)) • productCol g b
        + toField (U ((g,0) : Target d)) • productCol l b) x =
      U (pureTensor l g b x) := by
  have hU : U (pureTensor l g b x) =
      (g x * b x) • U ((l,0) : Target d)
        + (l x * b x) • U ((g,0) : Target d) := by
    rw [pureTensor_split l g b x,
      map_add U ((g x * b x) • ((l,0) : Target d))
        ((l x * b x) • ((g,0) : Target d)),
      map_smul U (g x * b x) ((l,0) : Target d),
      map_smul U (l x * b x) ((g,0) : Target d)]
  rw [hU, diag_add, tensor_diag_smul, tensor_diag_smul,
    diag_productCol, diag_productCol,
    pureTensor_scalar_swap (U ((l,0) : Target d)) (g x * b x),
    pureTensor_scalar_swap (U ((g,0) : Target d)) (l x * b x)]

/-- Alle linearen Bilder des reinen Tensors sind quadratische Abbildungen. -/
theorem pureTensor_inside (l g b : Covec d) :
    tensorIn (pureTensor l g b) ⊤ := by
  intro U
  exact ⟨toField (U ((l,0) : Target d)) • productCol g b
      + toField (U ((g,0) : Target d)) • productCol l b,
    Submodule.mem_top, fun x => pureTensor_factor l g b U x⟩

/-- Der gemischte Tensor ist punktweise die Summe zweier Geradentensoren. -/
theorem mixedTensor_apply (l g a b : Covec d) (x : Vec d) :
    mixedTensor l g a b x = lineTensor l a x + lineTensor g b x := rfl

/-- Die Polarform des gemischten Tensors ist die Summe der Polarformen. -/
theorem mixedTensor_pol (l g a b : Covec d) (x y : Vec d) :
    tensorPol (mixedTensor l g a b) x y =
      tensorPol (lineTensor l a) x y + tensorPol (lineTensor g b) x y := by
  simp only [tensorPol, mixedTensor_apply]
  abel

/-- Der gemischte Tensor erfüllt das Tensorgesetz. -/
theorem mixedTensor_law (l g a b : Covec d) :
    tensorLaw (mixedTensor l g a b) := by
  intro x y
  have ht := lineTensor_law l a x y
  have hu := lineTensor_law g b x y
  rw [mixedTensor_pol l g a b x y, mixedTensor_apply l g a b x]
  simp only [Prod.snd_add, Prod.fst_add, LinearMap.add_apply]
  calc
    _ = ((tensorPol (lineTensor l a) x y).2 +
          ((tensorPol (lineTensor l a) x y).1 x + (lineTensor l a x).1 y)) +
        ((tensorPol (lineTensor g b) x y).2 +
          ((tensorPol (lineTensor g b) x y).1 x + (lineTensor g b x).1 y)) := by
      abel
    _ = 0 := by rw [ht, hu, add_zero]

/-- Alle linearen Bilder des gemischten Tensors sind quadratische
Abbildungen. -/
theorem mixedTensor_inside (l g a b : Covec d) :
    tensorIn (mixedTensor l g a b) ⊤ := by
  intro U
  obtain ⟨p, _, hp⟩ := lineTensor_inside l a U
  obtain ⟨q, _, hq⟩ := lineTensor_inside g b U
  refine ⟨p + q, Submodule.mem_top, fun x => ?_⟩
  rw [diag_add, hp x, hq x]
  exact (map_add U (lineTensor l a x) (lineTensor g b x)).symm

end Gruppen2048.Binary.Third
