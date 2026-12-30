module
public import Gruppen2048.ShortMarkBasis

/-! Jeder im Quotientenübergang gefundene Modul besitzt das beschriebene
Koordinatensystem. Die Wirkung wird erst im nächsten Schritt ausgelesen. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open ShortNextForms
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q A : Type} [Group Q] [AddCommGroup A] {φ : Q →* AddAut A}
  {μ ν : A →+ ZMod 2} {O : Sym.Op A} {i : ℕ} {s : Bool}

theorem bin (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide +kernel

theorem same_z (M : Model φ μ ν) (D : Data O μ ν i) : M.z = D.z := by
  obtain ⟨b,hb⟩ := (M.ker _).mp ⟨D.z₁ 1,D.z₂ 1⟩
  have he : b = 1 := by
    rcases bin b with rfl | h
    · rw [map_zero,← map_zero D.z] at hb
      exact D.inj hb
    · exact h
  subst b
  ext a
  rcases bin a with rfl | rfl
  · simp
  · exact hb

def partV (x : A) (a : ZMod 2) : A := if a = 0 then 0 else x

theorem part_add {z : ZMod 2 →+ A} {x : A} (h : x+x = z (bit s 1)) (a b : ZMod 2) :
    partV x a + partV x b = partV x (a+b) + z (bit s (a*b)) := by
  rcases bin a with rfl | rfl <;> rcases bin b with rfl | rfl <;>
    simp [partV,show (1:ZMod 2)+1=0 by decide +kernel,show bit s 0 = 0 by cases s <;> rfl,h]

theorem coord (M : Model φ μ ν) (D : Data O μ ν i) (hs : i.testBit 6 = s) :
    ∃ e : V s ≃+ A, (∀ a, μ (e a) = X a) ∧ (∀ a, ν (e a) = Y a) ∧
      (∀ a, e (lowV s a) = D.z a) := by
  obtain ⟨x,hx,hx'⟩ := M.T.onto 1 0
  obtain ⟨y,hy,hy'⟩ := M.T.onto 0 1
  have x2 : x+x = D.z (bit s 1) := by rw [D.sq,hx,hs]
  have y2 : y+y = D.z (bit false 1) := by rw [D.sq,hy];cases i.testBit 6 <;> rfl
  let t : V s →+ A := {
    toFun a := partV x (X a) + partV y (Y a) + D.z (Z a)
    map_zero' := by
      change partV x 0 + partV y 0 + D.z 0 = 0
      simp [partV]
    map_add' a b := by
      change partV x (X a + X b) + partV y (Y a + Y b) + D.z (Z a + Z b + bit s (X a * X b)) = _
      have h := part_add y2 (Y a) (Y b)
      simp [bit] at h
      rw [map_add,map_add,← h]
      have h' := part_add x2 (X a) (X b)
      conv_rhs => rw [show partV x (X a) + partV y (Y a) + D.z (Z a) + (partV x (X b) + partV y (Y b) + D.z (Z b)) =
        (partV x (X a) + partV x (X b)) + (partV y (Y a) + partV y (Y b)) + (D.z (Z a) + D.z (Z b)) by abel,h']
      abel }
  have hxv (a : V s) : μ (t a) = X a := by
    change μ (partV x (X a) + partV y (Y a) + D.z (Z a)) = X a
    rcases bin (X a) with h | h <;> rcases bin (Y a) with k | k <;>
      simp [partV,h,k,hx,hy,D.z₁]
  have hyv (a : V s) : ν (t a) = Y a := by
    change ν (partV x (X a) + partV y (Y a) + D.z (Z a)) = Y a
    rcases bin (X a) with h | h <;> rcases bin (Y a) with k | k <;>
      simp [partV,h,k,hx',hy',D.z₂]
  have hzv (a : ZMod 2) : t (lowV s a) = D.z a := by
    change partV x 0 + partV y 0 + D.z a = _
    simp [partV]
  have hi : Function.Injective t := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨b,rfl⟩ := (lowV_ker a).mp ⟨(hxv a).symm.trans (by rw [ha,map_zero]),
      (hyv a).symm.trans (by rw [ha,map_zero])⟩
    rw [hzv] at ha
    rw [D.inj (ha.trans (map_zero D.z).symm),map_zero]
  have hu : Function.Surjective t := by
    intro a
    let u := v s (μ a) (ν a) 0
    obtain ⟨b,hb⟩ := (M.ker (a-t u)).mp ⟨by rw [map_sub,hxv]; exact sub_self _,
      by rw [map_sub,hyv]; exact sub_self _⟩
    rw [same_z M D] at hb
    exact ⟨lowV s b+u,by rw [map_add,hzv,hb,sub_add_cancel]⟩
  exact ⟨AddEquiv.ofBijective t ⟨hi,hu⟩,hxv,hyv,hzv⟩

#print axioms coord
end Gruppen2048.Fifth.ShortMark
