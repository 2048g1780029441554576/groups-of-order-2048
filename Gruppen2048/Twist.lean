module

public import Gruppen2048.Forms
public import Gruppen2048.Series
public import Mathlib.Algebra.Module.ZMod

/-!
# Gruppen aus binären quadratischen Abbildungen

Ein bilinearer Zusatzterm zum Produkt auf zwei Vektorräumen gibt eine
zentrale Erweiterung. Die Quadrate der Gruppenelemente bestimmen die
quadratische Abbildung. Erzeugen sie den ersten Faktor, so respektiert
jeder Gruppenisomorphismus diesen Faktor und induziert zwei Basiswechsel.
-/

@[expose] public section

namespace Gruppen2048.Binary

variable {d k : ℕ}

private theorem double_zero (x : Vec d) : x + x = 0 := by
  funext i
  change x i + x i = 0
  rw [← two_smul ℕ, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem cross_add_left (s : Family d k) (x y z : Vec d) :
    cross s (x + y) z = cross s x z + cross s y z := by
  simp only [cross, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]

private theorem cross_add_right (s : Family d k) (x y z : Vec d) :
    cross s x (y + z) = cross s x y + cross s x z := by
  simp only [cross, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

private theorem cross_zero_left (s : Family d k) (x : Vec d) : cross s 0 x = 0 := by
  simp [cross]

private theorem cross_zero_right (s : Family d k) (x : Vec d) : cross s x 0 = 0 := by
  simp [cross]

/-- Die von der Familie s bestimmte Gruppe auf zwei binären Vektorräumen. -/
def Twist (_s : Family d k) := Vec k × Vec d

instance (s : Family d k) : Finite (Twist s) := inferInstanceAs (Finite (Vec k × Vec d))

instance (s : Family d k) : Group (Twist s) where
  mul g h := (g.1 + h.1 + cross s g.2 h.2, g.2 + h.2)
  one := (0, 0)
  inv g := (g.1 + quad s g.2, g.2)
  mul_assoc := by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
    apply Prod.ext
    · change a + b + cross s x y + c + cross s (x + y) z =
        a + (b + c + cross s y z) + cross s x (y + z)
      rw [cross_add_left, cross_add_right]
      ac_rfl
    · exact add_assoc x y z
  one_mul := by
    rintro ⟨a, x⟩
    change (0 + a + cross s 0 x, 0 + x) = (a, x)
    rw [cross_zero_left, zero_add, add_zero, zero_add]
  mul_one := by
    rintro ⟨a, x⟩
    change (a + 0 + cross s x 0, x + 0) = (a, x)
    rw [cross_zero_right, add_zero, add_zero, add_zero]
  inv_mul_cancel := by
    rintro ⟨a, x⟩
    change (a + quad s x + a + quad s x, x + x) = (0, 0)
    rw [add_assoc (a + _), double_zero, double_zero]

private theorem card_vec (n : ℕ) : Nat.card (Vec n) = 2 ^ n := by
  rw [Vec, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]

theorem twist_card (s : Family d k) : Nat.card (Twist s) = 2 ^ (d + k) := by
  rw [Twist, Nat.card_prod, card_vec, card_vec, ← pow_add, add_comm]

def firstFactor (s : Family d k) (a : Vec k) : Twist s := (a, 0)
private def liftVec (s : Family d k) (x : Vec d) : Twist s := (0, x)

private theorem embed_add (s : Family d k) (a b : Vec k) :
    firstFactor s (a + b) = firstFactor s a * firstFactor s b := by
  change (a + b, (0 : Vec d)) = (a + b + cross s 0 0, (0 : Vec d) + 0)
  rw [cross_zero_left, add_zero, add_zero]

private theorem embed_lift (s : Family d k) (g : Twist s) :
    firstFactor s g.1 * liftVec s g.2 = g := by
  change (g.1 + 0 + cross s 0 g.2, 0 + g.2) = (g.1, g.2)
  rw [cross_zero_left, add_zero, add_zero, zero_add]

theorem twist_square (s : Family d k) (g : Twist s) :
    g ^ 2 = firstFactor s (quad s g.2) := by
  rw [sq]
  change (g.1 + g.1 + quad s g.2, g.2 + g.2) = (quad s g.2, 0)
  rw [double_zero, double_zero, zero_add]

private theorem snd_zero_of_first (s : Family d k) {g : Twist s}
    (hg : g ∈ series (Twist s) 1) : g.2 = 0 := by
  rw [series_one_eq] at hg
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨x, rfl⟩ := h
    exact congrArg (fun z : Twist s => z.2) (twist_square s x)
  | one => rfl
  | mul g h _ _ hg hh =>
    change g.2 + h.2 = 0
    rw [hg, hh, add_zero]
  | inv g _ hg => exact hg

private theorem embed_mem_first (s : Family d k)
    (hs : AddSubgroup.closure (Set.range (quad s)) = ⊤) (a : Vec k) :
    firstFactor s a ∈ series (Twist s) 1 := by
  have ha : a ∈ AddSubgroup.closure (Set.range (quad s)) := by rw [hs]; exact AddSubgroup.mem_top _
  induction ha using AddSubgroup.closure_induction with
  | mem a h =>
    obtain ⟨x, rfl⟩ := h
    rw [series_one_eq]
    exact Subgroup.subset_closure ⟨liftVec s x, (twist_square s (liftVec s x)).symm⟩
  | zero => exact (series (Twist s) 1).one_mem
  | add a b _ _ ha hb =>
    rw [embed_add]
    exact (series (Twist s) 1).mul_mem ha hb
  | neg a _ ha => rwa [neg_eq_of_add_eq_zero_left (double_zero a)]

/-- Das erste Glied besteht genau aus dem eingebetteten ersten Faktor. -/
theorem twist_first (s : Family d k)
    (hs : AddSubgroup.closure (Set.range (quad s)) = ⊤) :
    Nat.card (series (Twist s) 1) = 2 ^ k := by
  refine (Nat.card_congr (α := series (Twist s) 1) (β := Vec k) ?_).trans (card_vec k)
  exact {
    toFun := fun g => g.val.1
    invFun := fun a => ⟨firstFactor s a, embed_mem_first s hs a⟩
    left_inv := fun g => Subtype.ext (Prod.ext rfl (snd_zero_of_first s g.property).symm)
    right_inv := fun _ => rfl
  }

/-- Die im ersten Faktor liegenden Quadrate sind zentral und haben Ordnung höchstens zwei. -/
theorem twist_second (s : Family d k) : series (Twist s) 2 = ⊥ := by
  apply (series_succ_eq_bot_iff 1).mpr
  constructor
  · intro g hg
    rw [twist_square, snd_zero_of_first s hg, quad, cross_zero_left]
    rfl
  · intro g hg
    apply Subgroup.mem_center_iff.mpr
    intro h
    change (h.1 + g.1 + cross s h.2 g.2, h.2 + g.2) =
      (g.1 + h.1 + cross s g.2 h.2, g.2 + h.2)
    rw [snd_zero_of_first s hg, cross_zero_right, cross_zero_left, add_comm h.1,
      add_zero h.2, zero_add]

variable {s t : Family d k}

private theorem firstFactor_injective (s : Family d k) : Function.Injective (firstFactor s) :=
  fun _ _ h => congrArg (fun g : Twist s => g.1) h

private def project (g : Twist s) : Vec d := g.2

private theorem project_mul (g h : Twist s) : project (g * h) = project g + project h := rfl

private theorem project_firstFactor (a : Vec k) : project (firstFactor s a) = 0 := rfl

private def firstMap (e : Twist s ≃* Twist t) (a : Vec k) : Vec k := (e (firstFactor s a)).1

private def secondMap (e : Twist s ≃* Twist t) (x : Vec d) : Vec d := project (e (liftVec s x))

private theorem first_image (hs : AddSubgroup.closure (Set.range (quad s)) = ⊤)
    (e : Twist s ≃* Twist t) (a : Vec k) :
    e (firstFactor s a) = firstFactor t (firstMap e a) := by
  have h := Subgroup.mem_map_of_mem e.toMonoidHom (embed_mem_first s hs a)
  rw [series_iso] at h
  exact Prod.ext rfl (snd_zero_of_first t h)

private theorem second_image (hs : AddSubgroup.closure (Set.range (quad s)) = ⊤)
    (e : Twist s ≃* Twist t) (g : Twist s) : project (e g) = secondMap e (project g) := by
  calc
    _ = project (e (firstFactor s g.1 * liftVec s g.2)) := by rw [embed_lift]
    _ = secondMap e (project g) := by
      rw [map_mul, project_mul, first_image hs e, project_firstFactor, zero_add]
      rfl

private theorem firstMap_left (hs : AddSubgroup.closure (Set.range (quad s)) = ⊤)
    (ht : AddSubgroup.closure (Set.range (quad t)) = ⊤) (e : Twist s ≃* Twist t) (a : Vec k) :
    firstMap e.symm (firstMap e a) = a := by
  apply firstFactor_injective s
  rw [← first_image ht e.symm, ← first_image hs e, e.symm_apply_apply]

private theorem secondMap_left (ht : AddSubgroup.closure (Set.range (quad t)) = ⊤)
    (e : Twist s ≃* Twist t) (x : Vec d) : secondMap e.symm (secondMap e x) = x := by
  change secondMap e.symm (project (e (liftVec s x))) = x
  rw [← second_image ht e.symm, e.symm_apply_apply]
  rfl

/-- Isomorphe Gruppen liefern äquivalente quadratische Abbildungen. -/
theorem twist_iso (hs : AddSubgroup.closure (Set.range (quad s)) = ⊤)
    (ht : AddSubgroup.closure (Set.range (quad t)) = ⊤) (e : Twist s ≃* Twist t) :
    ∃ (a : Vec k ≃ₗ[F] Vec k) (b : Vec d ≃ₗ[F] Vec d), ∀ x, a (quad s x) = quad t (b x) := by
  let a : Vec k ≃+ Vec k := {
    toFun := firstMap e
    invFun := firstMap e.symm
    left_inv := firstMap_left hs ht e
    right_inv := firstMap_left ht hs e.symm
    map_add' := by
      intro x y
      apply firstFactor_injective t
      rw [← first_image hs e, embed_add, map_mul, first_image hs e, first_image hs e, embed_add]
  }
  let b : Vec d ≃+ Vec d := {
    toFun := secondMap e
    invFun := secondMap e.symm
    left_inv := secondMap_left ht e
    right_inv := secondMap_left hs e.symm
    map_add' := by
      intro x y
      change secondMap e (project (liftVec s x * liftVec s y)) = _
      rw [← second_image hs e, map_mul, project_mul]
      rfl
  }
  refine ⟨a.toLinearEquiv (ZMod.map_smul a), b.toLinearEquiv (ZMod.map_smul b), ?_⟩
  intro x
  apply firstFactor_injective t
  have h := map_pow e (liftVec s x) 2
  rw [twist_square, twist_square, first_image hs e] at h
  exact h

end Gruppen2048.Binary
