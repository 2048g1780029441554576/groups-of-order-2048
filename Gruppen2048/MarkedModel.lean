module

public import Gruppen2048.Marked
public import Gruppen2048.FactorModel
public import Gruppen2048.Bits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Realisierung markierter Daten durch explizite Gruppen

Zu `p : Marked d` und `2 ≤ h` wird eine Gruppe der Ordnung `2 ^ (d + h)`
konstruiert, die `HasMarked p h t π` erfüllt. Der Kern ist die zyklische Gruppe
`Multiplicative (ZMod (2 ^ h))`, der Quotient ist `Multiplicative (Vec d)`.

Hauptergebnisse:

* `normal`: Der Kozykel zu `l` und einer biadditiven Form ist normalisiert.
* `hasMarked_model`: Realisierung für jede biadditive Form `β` mit
  Symmetrisierung `p.b`.
* `upper_symmetrize`: Das obere Dreieck von `p.b` hat Symmetrisierung `p.b`.
* `hasMarked_markedGroup`, `card_markedGroup`, `exists_hasMarked`:
  die konkrete Realisierung.
-/

@[expose] public section

namespace Gruppen2048.MarkedModel

open Gruppen2048.Binary
open Gruppen2048.FactorModel
open Multiplicative (toAdd)
open scoped commutatorElement

variable {d : ℕ}

section Zweierkoerper

/-- Der Zweierkörper hat nur zwei Elemente. -/
theorem f_cases : ∀ c : F, c = 0 ∨ c = 1 := by decide

theorem f_add_self : ∀ a : F, a + a = 0 := by decide

theorem f_add_add_self : ∀ a b : F, a + b + b = a := by decide

theorem val_mul_self : ∀ a : F, a.val * a.val = a.val := by decide

/-- Der Übertrag bei der Addition zweier Bits. -/
theorem val_add_carry : ∀ a b : F,
    (a + b).val + 2 * (a.val * b.val) = a.val + b.val := by decide

/-- Die Kozykelgleichung für das Produkt der Bitvertreter. -/
theorem val_carry : ∀ a b c : F,
    a.val * b.val + (a + b).val * c.val =
      b.val * c.val + a.val * (b + c).val := by decide

/-- Potenzen einer Involution mit Bitexponenten sind additiv. -/
theorem pow_val_add {M : Type*} [Monoid M] {z : M} (hz : z ^ 2 = 1) (a b : F) :
    z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  have e := val_add_carry a b
  rw [← pow_add, ← e, pow_add, pow_mul, hz, one_pow, mul_one]

/-- Jede additive Funktion ist durch ihre Werte auf den Einheitsvektoren
bestimmt. -/
theorem additive_expand (g : Vec d → F) (hg : ∀ x y, g (x + y) = g x + g y)
    (x : Vec d) : g x = ∑ i, x i * g (unit i) := by
  let G : Vec d →+ F := AddMonoidHom.mk' g hg
  have hs : ∀ (c : F) (v : Vec d), G (c • v) = c * G v := by
    intro c v
    rcases f_cases c with hc | hc
    · rw [hc, zero_smul, zero_mul, map_zero]
    · rw [hc, one_smul, one_mul]
  have key : G x = ∑ i, x i * G (unit i) := by
    calc G x = G (∑ i, x i • unit i) := by rw [vec_units x]
      _ = ∑ i, G (x i • unit i) := map_sum G _ _
      _ = ∑ i, x i * G (unit i) := Finset.sum_congr rfl fun i _ => hs _ _
  exact key

end Zweierkoerper

section Kern

/-- Der zyklische Kern der Ordnung `2 ^ h`. -/
abbrev Kern (h : ℕ) := Multiplicative (ZMod (2 ^ h))

/-- Der Erzeuger des Kerns. -/
noncomputable def t0 (h : ℕ) : Kern h := Multiplicative.ofAdd 1

/-- Die Involution des Kerns. -/
noncomputable def z0 (h : ℕ) : Kern h := t0 h ^ (2 ^ (h - 1))

theorem t0_pow (h n : ℕ) :
    t0 h ^ n = Multiplicative.ofAdd (n : ZMod (2 ^ h)) := by
  unfold t0
  rw [← ofAdd_nsmul, nsmul_one]

theorem t0_pow_eq_one_iff (h n : ℕ) : t0 h ^ n = 1 ↔ 2 ^ h ∣ n := by
  rw [← CharP.cast_eq_zero_iff (ZMod (2 ^ h)) (2 ^ h) n, t0_pow, ← ofAdd_zero]
  exact Multiplicative.ofAdd.injective.eq_iff

theorem orderOf_t0 (h : ℕ) : orderOf (t0 h) = 2 ^ h :=
  Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one ((t0_pow_eq_one_iff h _).2 (dvd_refl _)))
    ((t0_pow_eq_one_iff h _).1 (pow_orderOf_eq_one _))

/-- Jedes Element des Kerns ist eine Potenz des Erzeugers. -/
theorem exists_t0_pow {h : ℕ} (a : Kern h) : ∃ n : ℕ, a = t0 h ^ n := by
  have : NeZero ((2 : ℕ) ^ h) := ⟨pow_ne_zero h two_ne_zero⟩
  have hv : ((ZMod.val (toAdd a) : ℕ) : ZMod (2 ^ h)) = toAdd a := by
    exact ZMod.natCast_zmod_val _
  exact ⟨ZMod.val (toAdd a),
    ((t0_pow h _).trans (congrArg Multiplicative.ofAdd hv)).symm⟩

theorem z0_sq {h : ℕ} (hh : 1 ≤ h) : z0 h ^ 2 = 1 := by
  have e : (2 : ℕ) ^ (h - 1) * 2 = 2 ^ h := by
    rw [← pow_succ, Nat.sub_add_cancel hh]
  unfold z0
  rw [← pow_mul]
  exact (t0_pow_eq_one_iff h _).2 (dvd_of_eq e.symm)

theorem card_kern (h : ℕ) : Nat.card (Kern h) = 2 ^ h := by
  have : NeZero ((2 : ℕ) ^ h) := ⟨pow_ne_zero h two_ne_zero⟩
  have e : Nat.card (Kern h) = Nat.card (ZMod (2 ^ h)) :=
    Nat.card_congr Multiplicative.toAdd
  rw [e, Nat.card_eq_fintype_card, ZMod.card]

theorem card_quotient (d : ℕ) : Nat.card (Multiplicative (Vec d)) = 2 ^ d := by
  have e : Nat.card (Multiplicative (Vec d)) = Nat.card (Fin d → ZMod 2) :=
    Nat.card_congr Multiplicative.toAdd
  rw [e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Der Quotient hat den Exponenten höchstens zwei. -/
theorem quotient_mul_self (q : Multiplicative (Vec d)) : q * q = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul, toAdd_one]
  funext i
  exact f_add_self _

end Kern

section Kozykel

/-- Biadditive Formen auf `Vec d`. -/
structure Biadditive (β : Vec d → Vec d → F) : Prop where
  left : ∀ x y z, β (x + y) z = β x z + β y z
  right : ∀ x y z, β x (y + z) = β x y + β x z

theorem Biadditive.zero_left {β : Vec d → Vec d → F} (hβ : Biadditive β)
    (y : Vec d) : β 0 y = 0 := by
  have e := hβ.left 0 0 y
  rw [add_zero] at e
  exact add_left_cancel (a := β 0 y) (by rw [← e, add_zero])

theorem Biadditive.zero_right {β : Vec d → Vec d → F} (hβ : Biadditive β)
    (x : Vec d) : β x 0 = 0 := by
  have e := hβ.right x 0 0
  rw [add_zero] at e
  exact add_left_cancel (a := β x 0) (by rw [← e, add_zero])

/-- Der Kozykel in additiver Schreibweise der Argumente. -/
noncomputable def coc (h : ℕ) (l : Vec d →ₗ[F] F) (β : Vec d → Vec d → F)
    (x y : Vec d) : Kern h :=
  t0 h ^ ((l x).val * (l y).val) * z0 h ^ (β x y).val

/-- Umordnung für die Kozykelgleichung. -/
theorem rearrange_coc {A : Type*} [CommGroup A] (p q r s u v w : A)
    (e : p * q = r * s) :
    p * u * (q * (v * w)) = r * w * (s * (u * v)) := by
  calc p * u * (q * (v * w)) = p * q * (u * v * w) := by ac_rfl
    _ = r * s * (u * v * w) := by rw [e]
    _ = r * w * (s * (u * v)) := by ac_rfl

theorem coc_zero_left (h : ℕ) (l : Vec d →ₗ[F] F) {β : Vec d → Vec d → F}
    (hβ : Biadditive β) (y : Vec d) : coc h l β 0 y = 1 := by
  simp [coc, hβ.zero_left y]

theorem coc_zero_right (h : ℕ) (l : Vec d →ₗ[F] F) {β : Vec d → Vec d → F}
    (hβ : Biadditive β) (x : Vec d) : coc h l β x 0 = 1 := by
  simp [coc, hβ.zero_right x]

/-- Die Kozykelgleichung. -/
theorem coc_assoc {h : ℕ} (hh : 1 ≤ h) (l : Vec d →ₗ[F] F)
    {β : Vec d → Vec d → F} (hβ : Biadditive β) (x y w : Vec d) :
    coc h l β x y * coc h l β (x + y) w =
      coc h l β y w * coc h l β x (y + w) := by
  have hz := z0_sq hh
  unfold coc
  rw [map_add l x y, map_add l y w, hβ.left x y w, hβ.right x y w,
    pow_val_add hz (β x w) (β y w), pow_val_add hz (β x y) (β x w)]
  exact rearrange_coc _ _ _ _ _ _ _
    (by rw [← pow_add, ← pow_add, val_carry (l x) (l y) (l w)])

/-- Vertauschen der Argumente ändert den Kozykel um die Symmetrisierung. -/
theorem coc_swap {h : ℕ} (hh : 1 ≤ h) (l : Vec d →ₗ[F] F)
    (β : Vec d → Vec d → F) (x y : Vec d) :
    coc h l β x y = z0 h ^ (β x y + β y x).val * coc h l β y x := by
  have hz := z0_sq hh
  have e : z0 h ^ (β x y).val =
      z0 h ^ (β x y + β y x).val * z0 h ^ (β y x).val := by
    rw [← pow_val_add hz (β x y + β y x) (β y x), f_add_add_self]
  unfold coc
  rw [e, Nat.mul_comm (l x).val (l y).val]
  exact mul_left_comm _ _ _

/-- Zusammenfassen der Potenzen in einem Quadrat. -/
theorem square_exponent {M : Type*} [Monoid M] (t : M) (n a b e : ℕ) :
    t ^ n * t ^ n * (t ^ (a * a) * (t ^ e) ^ b) =
      t ^ (n + n + (a * a + e * b)) := by
  rw [pow_add t (n + n), pow_add t n n, pow_add t (a * a), pow_mul t e b]

theorem exponent_eq (n a c b : ℕ) (ha : a * a = a) :
    n + n + (a * a + 2 * c * b) = 2 * (n + c * b) + a := by
  rw [ha, Nat.mul_assoc 2 c b]
  generalize c * b = m
  omega

/-- Der Kernanteil eines Quadrats. -/
theorem square_coc {h : ℕ} (hh : 2 ≤ h) (l : Vec d →ₗ[F] F)
    (β : Vec d → Vec d → F) (n : ℕ) (x : Vec d) :
    t0 h ^ n * t0 h ^ n * coc h l β x x =
      t0 h ^ (2 * (n + 2 ^ (h - 2) * (β x x).val) + (l x).val) := by
  have he : (2 : ℕ) ^ (h - 1) = 2 * 2 ^ (h - 2) := by
    have e : h - 1 = h - 2 + 1 := by omega
    rw [e, pow_succ, Nat.mul_comm]
  unfold coc z0
  rw [square_exponent, he, exponent_eq _ _ _ _ (val_mul_self (l x))]

/-- Der Kozykel auf dem multiplikativ geschriebenen Quotienten. -/
noncomputable def cocycle (h : ℕ) (l : Vec d →ₗ[F] F) (β : Vec d → Vec d → F)
    (x y : Multiplicative (Vec d)) : Kern h :=
  coc h l β (toAdd x) (toAdd y)

/-- Der Kozykel ist normalisiert. -/
theorem normal {h : ℕ} (hh : 2 ≤ h) (l : Vec d →ₗ[F] F)
    {β : Vec d → Vec d → F} (hβ : Biadditive β) :
    IsNormalizedCocycle (cocycle h l β) where
  one_left x := by
    change coc h l β (toAdd (1 : Multiplicative (Vec d))) (toAdd x) = 1
    rw [toAdd_one]
    exact coc_zero_left h l hβ _
  one_right x := by
    change coc h l β (toAdd x) (toAdd (1 : Multiplicative (Vec d))) = 1
    rw [toAdd_one]
    exact coc_zero_right h l hβ _
  assoc x y w := by
    change coc h l β (toAdd x) (toAdd y) * coc h l β (toAdd (x * y)) (toAdd w) =
      coc h l β (toAdd y) (toAdd w) * coc h l β (toAdd x) (toAdd (y * w))
    rw [toAdd_mul x y, toAdd_mul y w]
    exact coc_assoc (by omega) l hβ _ _ _

end Kozykel

section Realisierung

/-- Das Bild des zyklischen Kerns wird vom Bild des Erzeugers erzeugt. -/
theorem range_eq_zpowers {Q : Type*} [Group Q] {h : ℕ} {f : Q → Q → Kern h}
    (hf : IsNormalizedCocycle f) :
    (inclusion hf).range = Subgroup.zpowers (inclusion hf (t0 h)) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hx
    obtain ⟨n, rfl⟩ := exists_t0_pow a
    rw [map_pow]
    exact pow_mem (Subgroup.mem_zpowers _) n
  · rw [Subgroup.zpowers_le]
    exact MonoidHom.mem_range.mpr ⟨t0 h, rfl⟩

/-- Ein Kommutator wird aus der Vertauschungsrelation abgelesen. -/
theorem commutator_of_swap {G : Type*} [Group G] {x y c : G}
    (e : x * y = c * (y * x)) : ⁅x, y⁆ = c := by
  rw [commutatorElement_def, e, ← mul_assoc c y x, mul_inv_cancel_right,
    mul_inv_cancel_right]

/-- Vertauschungsrelation im Modell. -/
theorem model_swap {h : ℕ} (hh : 2 ≤ h) (l : Vec d →ₗ[F] F)
    {β : Vec d → Vec d → F} (hβ : Biadditive β) (x y : Model (normal hh l hβ)) :
    x * y = inclusion (normal hh l hβ)
      (z0 h ^ (β (toAdd x.q) (toAdd y.q) + β (toAdd y.q) (toAdd x.q)).val) *
        (y * x) := by
  refine Model.ext ?_ ?_
  · change x.k * y.k * coc h l β (toAdd x.q) (toAdd y.q) =
      z0 h ^ (β (toAdd x.q) (toAdd y.q) + β (toAdd y.q) (toAdd x.q)).val *
        (y.k * x.k * coc h l β (toAdd y.q) (toAdd x.q)) *
          cocycle h l β 1 (y.q * x.q)
    rw [(normal hh l hβ).one_left, mul_one,
      coc_swap (by omega) l β (toAdd x.q) (toAdd y.q), mul_comm x.k y.k]
    exact mul_left_comm _ _ _
  · change x.q * y.q = 1 * (y.q * x.q)
    rw [one_mul, mul_comm x.q y.q]

/-- Jede biadditive Form mit Symmetrisierung `p.b` realisiert die Daten `p`. -/
theorem hasMarked_model (p : Marked d) {h : ℕ} (hh : 2 ≤ h)
    {β : Vec d → Vec d → F} (hβ : Biadditive β)
    (hs : ∀ x y, β x y + β y x = p.b x y) :
    HasMarked p h (inclusion (normal hh p.l hβ) (t0 h))
      (projection (normal hh p.l hβ)) where
  onto := projection_surjective _
  ker := (projection_ker _).trans (range_eq_zpowers _)
  order := (orderOf_injective (inclusion (normal hh p.l hβ))
    (inclusion_injective _) (t0 h)).trans (orderOf_t0 h)
  central := range_le_center _ (MonoidHom.mem_range.mpr ⟨t0 h, rfl⟩)
  squares x := by
    obtain ⟨n, hn⟩ := exists_t0_pow x.k
    refine ⟨n + 2 ^ (h - 2) * (β (toAdd x.q) (toAdd x.q)).val, ?_⟩
    have e : x * x = inclusion (normal hh p.l hβ)
        (t0 h ^ (2 * (n + 2 ^ (h - 2) * (β (toAdd x.q) (toAdd x.q)).val) +
          (p.l (toAdd x.q)).val)) := by
      refine Model.ext ?_ (quotient_mul_self x.q)
      change x.k * x.k * coc h p.l β (toAdd x.q) (toAdd x.q) = _
      rw [hn]
      exact square_coc hh p.l β n (toAdd x.q)
    exact (pow_two x).trans
      (e.trans (map_pow (inclusion (normal hh p.l hβ)) (t0 h) _))
  bracket x y := by
    have e := commutator_of_swap (model_swap hh p.l hβ x y)
    rw [hs] at e
    have e' : inclusion (normal hh p.l hβ)
        (z0 h ^ (p.b (toAdd x.q) (toAdd y.q)).val) =
        (inclusion (normal hh p.l hβ) (t0 h) ^ (2 ^ (h - 1) : ℕ)) ^
          (p.b (toAdd x.q) (toAdd y.q)).val := by
      unfold z0
      rw [map_pow, map_pow]
    exact e.trans e'

/-- Die Ordnung des Modells. -/
theorem card_normal_model {h : ℕ} (hh : 2 ≤ h) (l : Vec d →ₗ[F] F)
    {β : Vec d → Vec d → F} (hβ : Biadditive β) :
    Nat.card (Model (normal hh l hβ)) = 2 ^ (d + h) := by
  calc Nat.card (Model (normal hh l hβ))
      = Nat.card (Kern h) * Nat.card (Multiplicative (Vec d)) := card_model _
    _ = 2 ^ (d + h) := by
      rw [card_kern, card_quotient, ← pow_add, Nat.add_comm h d]

end Realisierung

section OberesDreieck

theorem b_add_right (p : Marked d) (x y z : Vec d) :
    p.b x (y + z) = p.b x y + p.b x z := by
  rw [p.symm x (y + z), p.add y z x, p.symm y x, p.symm z x]

/-- Die Einträge des strikten oberen Dreiecks der Grammatrix. -/
noncomputable def coef (p : Marked d) (i j : Fin d) : F :=
  if i < j then p.b (unit i) (unit j) else 0

theorem coef_add (p : Marked d) (i j : Fin d) :
    coef p i j + coef p j i = p.b (unit i) (unit j) := by
  unfold coef
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [ite_eq_left hij, ite_eq_right (lt_asymm hij), add_zero]
  · subst hij
    simp [p.alt]
  · rw [ite_eq_right (lt_asymm hij), ite_eq_left hij, zero_add]
    exact p.symm _ _

/-- Die Bilinearform zum strikten oberen Dreieck. -/
noncomputable def upper (p : Marked d) (x y : Vec d) : F :=
  ∑ i, ∑ j, x i * y j * coef p i j

theorem upper_biadditive (p : Marked d) : Biadditive (upper p) where
  left x y z := by
    unfold upper
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, add_mul, add_mul]
  right x y z := by
    unfold upper
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, mul_add, add_mul]

/-- Entwicklung der Form in beiden Argumenten nach Einheitsvektoren. -/
theorem b_expand (p : Marked d) (x y : Vec d) :
    p.b x y = ∑ i, ∑ j, x i * (y j * p.b (unit i) (unit j)) := by
  have inner : ∀ i : Fin d, x i * p.b (unit i) y =
      ∑ j, x i * (y j * p.b (unit i) (unit j)) := by
    intro i
    rw [← Finset.mul_sum]
    exact congrArg (fun c : F => x i * c)
      (additive_expand (p.b (unit i)) (fun u v => b_add_right p _ u v) y)
  calc p.b x y = ∑ i, x i * p.b (unit i) y :=
        additive_expand (fun v => p.b v y) (fun u v => p.add u v y) x
    _ = ∑ i, ∑ j, x i * (y j * p.b (unit i) (unit j)) :=
        Finset.sum_congr rfl fun i _ => inner i

/-- Die Symmetrisierung des oberen Dreiecks ist die gegebene Form. -/
theorem upper_symmetrize (p : Marked d) (x y : Vec d) :
    upper p x y + upper p y x = p.b x y := by
  have h1 : upper p y x = ∑ i, ∑ j, y j * x i * coef p j i := by
    unfold upper
    exact Finset.sum_comm
  rw [h1, b_expand p x y]
  unfold upper
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (y j) (x i), ← mul_add, coef_add, mul_assoc]

end OberesDreieck

section Ergebnis

/-- Die explizite Gruppe zu den markierten Daten `p`. -/
abbrev MarkedGroup (p : Marked d) {h : ℕ} (hh : 2 ≤ h) : Type :=
  Model (normal hh p.l (upper_biadditive p))

/-- Der ausgezeichnete zentrale Erzeuger. -/
noncomputable def markedGen (p : Marked d) {h : ℕ} (hh : 2 ≤ h) :
    MarkedGroup p hh :=
  inclusion (normal hh p.l (upper_biadditive p)) (t0 h)

/-- Die Projektion auf den elementar abelschen Quotienten. -/
noncomputable def markedProj (p : Marked d) {h : ℕ} (hh : 2 ≤ h) :
    MarkedGroup p hh →* Multiplicative (Vec d) :=
  projection (normal hh p.l (upper_biadditive p))

/-- Die explizite Gruppe realisiert die Daten `p`. -/
theorem hasMarked_markedGroup (p : Marked d) {h : ℕ} (hh : 2 ≤ h) :
    HasMarked p h (markedGen p hh) (markedProj p hh) :=
  hasMarked_model p hh (upper_biadditive p) (upper_symmetrize p)

/-- Die Ordnung der expliziten Gruppe. -/
theorem card_markedGroup (p : Marked d) {h : ℕ} (hh : 2 ≤ h) :
    Nat.card (MarkedGroup p hh) = 2 ^ (d + h) :=
  card_normal_model hh p.l (upper_biadditive p)

/-- Alle markierten Daten werden durch eine Gruppe der Ordnung `2 ^ (d + h)`
realisiert. -/
theorem exists_hasMarked (p : Marked d) {h : ℕ} (hh : 2 ≤ h) :
    ∃ (G : Type) (_ : Group G) (t : G) (π : G →* Multiplicative (Vec d)),
      Nat.card G = 2 ^ (d + h) ∧ HasMarked p h t π :=
  ⟨MarkedGroup p hh, inferInstance, markedGen p hh, markedProj p hh,
    card_markedGroup p hh, hasMarked_markedGroup p hh⟩

end Ergebnis

end Gruppen2048.MarkedModel
