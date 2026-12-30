module

public import Gruppen2048.PcSpaceCount

/-!
# Abstieg einer linearen Wirkung entlang einer surjektiven Abbildung

Sei `π` eine surjektive lineare Abbildung. Erhält eine lineare Gruppenwirkung
den Kern von `π`, so induziert sie eine lineare Gruppenwirkung auf dem
Zielraum, und `π` ist mit beiden Wirkungen verträglich.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Erhält `T` den Kern von `π`, so hängt `π (T x)` nur von `π x` ab. -/
private theorem descends_congr {d e : ℕ} (π : Vec d →ₗ[F] Vec e)
    (T : BasisChange d) (hT : ∀ x, x ∈ π.ker → T x ∈ π.ker)
    {x y : Vec d} (h : π x = π y) : π (T x) = π (T y) := by
  -- Die Differenz liegt im Kern, und dieser bleibt unter T erhalten.
  have hk : x - y ∈ π.ker := by
    rw [LinearMap.mem_ker, map_sub π, h, sub_self]
  have h0 : π (T (x - y)) = 0 := LinearMap.mem_ker.mp (hT _ hk)
  rw [map_sub T, map_sub π] at h0
  exact sub_eq_zero.mp h0

/-- Ist `a * b = 1`, so heben sich die Wirkungen von `a` und `b` auf. -/
private theorem descends_cancel {A : Type} [Group A] {d : ℕ}
    (ρ : A →* BasisChange d) (a b : A) (hab : a * b = 1) (x : Vec d) :
    ρ a (ρ b x) = x := by
  have h1 : ρ (a * b) x = ρ a (ρ b x) := by
    have h := congrArg (fun f : BasisChange d => f x) (map_mul ρ a b)
    exact h
  have h2 : ρ 1 x = x := by
    have h := congrArg (fun f : BasisChange d => f x) (map_one ρ)
    exact h
  rw [← h1, hab]
  exact h2

/-- Zwei zueinander inverse Basiswechsel, die beide den Kern von `π` erhalten,
induzieren einen Basiswechsel des Zielraums. -/
private theorem descends_change {d e : ℕ} (π : Vec d →ₗ[F] Vec e)
    (hs : Function.Surjective π) (T S : BasisChange d)
    (hT : ∀ x, x ∈ π.ker → T x ∈ π.ker)
    (hS : ∀ x, x ∈ π.ker → S x ∈ π.ker)
    (hTS : ∀ x, T (S x) = x) (hST : ∀ x, S (T x) = x) :
    ∃ t : BasisChange e, ∀ v, π (T v) = t (π v) := by
  -- Ein mengentheoretischer Schnitt genügt; die Linearität folgt aus der
  -- Unabhängigkeit von der Wahl des Urbilds.
  obtain ⟨s, hsec⟩ : ∃ s : Vec e → Vec d, ∀ w, π (s w) = w :=
    ⟨Function.surjInv hs, Function.surjInv_eq hs⟩
  have hadd : ∀ v w : Vec e,
      π (T (s (v + w))) = π (T (s v)) + π (T (s w)) := by
    intro v w
    have h1 : π (s (v + w)) = π (s v + s w) := by
      rw [map_add π, hsec (v + w), hsec v, hsec w]
    have h2 := descends_congr π T hT h1
    rw [map_add T, map_add π] at h2
    exact h2
  have hsmul : ∀ (r : F) (w : Vec e),
      π (T (s (r • w))) = r • π (T (s w)) := by
    intro r w
    have h1 : π (s (r • w)) = π (r • s w) := by
      rw [map_smul π, hsec (r • w), hsec w]
    have h2 := descends_congr π T hT h1
    rw [map_smul T, map_smul π] at h2
    exact h2
  have hleft : ∀ w : Vec e, π (S (s (π (T (s w))))) = w := by
    intro w
    have h := descends_congr π S hS (hsec (π (T (s w))))
    rw [hST (s w), hsec w] at h
    exact h
  have hright : ∀ w : Vec e, π (T (s (π (S (s w))))) = w := by
    intro w
    have h := descends_congr π T hT (hsec (π (S (s w))))
    rw [hTS (s w), hsec w] at h
    exact h
  have hinter : ∀ v : Vec d, π (T v) = π (T (s (π v))) := by
    intro v
    exact (descends_congr π T hT (hsec (π v))).symm
  exact ⟨{
    toFun := fun w => π (T (s w))
    map_add' := hadd
    map_smul' := hsmul
    invFun := fun w => π (S (s w))
    left_inv := hleft
    right_inv := hright }, fun v => hinter v⟩

/-- Eine lineare Wirkung, die den Kern einer surjektiven linearen Abbildung `π`
erhält, induziert eine lineare Wirkung auf dem Zielraum von `π`. -/
theorem descends {A : Type} [Group A] {d e : ℕ} (ρ : A →* BasisChange d)
    (π : Vec d →ₗ[F] Vec e) (hs : Function.Surjective π)
    (hf : ∀ a x, x ∈ π.ker → ρ a x ∈ π.ker) :
    ∃ σ : A →* BasisChange e, ∀ a v, π (ρ a v) = σ a (π v) := by
  -- Die Umkehrabbildung von ρ a ist ρ a⁻¹ und erhält ebenfalls den Kern.
  have hex : ∀ a : A, ∃ t : BasisChange e, ∀ v, π (ρ a v) = t (π v) :=
    fun a => descends_change π hs (ρ a) (ρ a⁻¹) (hf a) (hf a⁻¹)
      (fun x => descends_cancel ρ a a⁻¹ (mul_inv_cancel a) x)
      (fun x => descends_cancel ρ a⁻¹ a (inv_mul_cancel a) x)
  obtain ⟨t, ht⟩ : ∃ t : A → BasisChange e, ∀ a v, π (ρ a v) = t a (π v) :=
    ⟨fun a => Classical.choose (hex a), fun a => Classical.choose_spec (hex a)⟩
  -- Da π surjektiv ist, übertragen sich Eins und Produkt.
  have hone : t 1 = 1 := by
    apply LinearEquiv.ext
    intro w
    obtain ⟨v, rfl⟩ := hs w
    have h1 : ρ 1 v = v := by
      have h := congrArg (fun f : BasisChange d => f v) (map_one ρ)
      exact h
    have h := ht 1 v
    rw [h1] at h
    exact h.symm
  have hmul : ∀ a b : A, t (a * b) = t a * t b := by
    intro a b
    apply LinearEquiv.ext
    intro w
    obtain ⟨v, rfl⟩ := hs w
    have h1 : ρ (a * b) v = ρ a (ρ b v) := by
      have h := congrArg (fun f : BasisChange d => f v) (map_mul ρ a b)
      exact h
    have h := ht (a * b) v
    rw [h1, ht a, ht b] at h
    exact h.symm
  exact ⟨{ toFun := t, map_one' := hone, map_mul' := hmul }, fun a v => ht a v⟩

end Gruppen2048.Binary.Space
