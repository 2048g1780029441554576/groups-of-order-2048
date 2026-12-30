module
public import Gruppen2048.ShortMarkAction

/-! Die aus dem Abstieg gelesene Wirkung ist zum Standardparameter äquivalent. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC ShortNextForms
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q A B : Type} [Group Q] [AddCommGroup A] [AddCommGroup B] {φ : Q →* AddAut A}
  {ψ : Q →* AddAut B} {μ ν : A →+ ZMod 2} {i : ℕ} {s : Bool} {rs : Code} {xs : List Q}
  {π : Q →* TopV}

theorem extend (hp : PC.Presents rs xs) (α : Q ≃* Q) (β : A ≃+ B)
    (h : ∀ j (hj : j < xs.length) a, β (φ xs[j] a) = ψ (α xs[j]) (β a)) :
    ∀ x a, β (φ x a) = ψ (α x) (β a) := by
  let m : Q →* AddAut B := {
    toFun x := (β.symm.trans (φ x)).trans β
    map_one' := by rw [map_one]; ext a; exact β.apply_symm_apply a
    map_mul' x y := by
      rw [map_mul]
      apply AddEquiv.ext
      intro a
      change β (φ x (φ y (β.symm a))) = β (φ x (β.symm (β (φ y (β.symm a)))))
      rw [β.symm_apply_apply] }
  have he : m = ψ.comp α.toMonoidHom := by
    apply hp.hom_ext_getElem
    intro j hj
    apply AddEquiv.ext
    intro b
    change β (φ xs[j] (β.symm b)) = ψ (α xs[j]) b
    rw [h j hj,β.apply_symm_apply]
  intro x a
  change _ = (ψ.comp α.toMonoidHom) x (β a)
  rw [← he]
  change _ = β (φ x (β.symm (β a)))
  rw [β.symm_apply_apply]

theorem dirAt (hπ : xs.map π = dirs) (j : ℕ) (hj : j < xs.length) :
    π xs[j] = dirs.getD j 1 := by
  rw [← hπ]
  simp [List.getD_eq_getElem?_getD,hj]

theorem lenDirs (hπ : xs.map π = dirs) : xs.length = 8 := by
  rw [← List.length_map (f := π),hπ]; rfl

theorem std_at (hπ : xs.map π = dirs) (s : Bool) (i j : ℕ) (hj : j < xs.length)
    (hk : j < 3) (a : V s) :
    action π s i xs[j] a = a + lowV s (bit (i.testBit (3+j)) (X a) + bit (i.testBit j) (Y a)) := by
  rw [action_apply,dirAt hπ j hj,chi_dir i 3 j hk,chi_dir i 0 j hk,Nat.zero_add]

theorem late_at (hπ : xs.map π = dirs) (s : Bool) (i j : ℕ) (hj : j < xs.length)
    (hk : 3 ≤ j) (a : V s) : action π s i xs[j] a = a := by
  have he : dirs.getD j 1 = 1 := by
    have := lenDirs hπ
    have h8 : j < 8 := by omega
    interval_cases j <;> rfl
  rw [action_apply,dirAt hπ j hj,he,chi_one,chi_one]
  simp

theorem standard (hp : PC.Presents rs xs) (hπ : xs.map π = dirs)
    (h1 : series Q 1 = lastGens xs 3)
    (M : Model φ μ ν) (D : Data (M.op xs) μ ν i) (hs : i.testBit 6 = s) :
    Related (action π s i) φ := by
  obtain ⟨e,he,hf,hg⟩ := coord M D hs
  refine ⟨1,e,extend hp 1 e ?_⟩
  intro j hj a
  change _ = φ xs[j] (e a)
  by_cases hk : j < 3
  · have hm := D.mov j hk (e a)
    change step φ xs j (e a) = _ at hm
    rw [step,if_pos hk,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,
        delta_eq,he,hf] at hm
    rw [std_at hπ s i j hj hk,map_add,hg,← hm]
    abel
  · have hm : xs[j] ∈ series Q 1 := by
      rw [h1,lastGens]
      apply Subgroup.subset_closure
      change xs[j] ∈ xs.drop 3
      rw [List.mem_drop_iff_getElem]
      refine ⟨j-3,by omega,?_⟩
      simp only [Nat.add_sub_of_le (show 3 ≤ j by omega)]
    rw [late_at hπ s i j hj (by omega),MonoidHom.mem_ker.mp (M.trivial hm)]
    rfl

#print axioms standard
end Gruppen2048.Fifth.ShortMark
