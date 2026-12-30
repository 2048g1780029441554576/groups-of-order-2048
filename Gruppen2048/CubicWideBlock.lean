module

public import Gruppen2048.CubicWideClasses

/-! Block coordinates for the stabilizer of forms supported on the
first summand. The lower left block is unrestricted. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d e r n : ℕ} {s : Family d e} {I : Type}

abbrev Split (d r n : ℕ) := Vec d ≃ₗ[F] Vec r × Vec n
abbrev Lower (r n : ℕ) := Vec r →ₗ[F] Vec n

def triangular (a : First r) (c : First n) (b : Lower r n) :
    (Vec r × Vec n) ≃ₗ[F] (Vec r × Vec n) where
  toFun x := (a x.1,b x.1 + c x.2)
  invFun y := (a.symm y.1,c.symm (y.2 - b (a.symm y.1)))
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    exact Prod.ext rfl (add_add_add_comm _ _ _ _)
  map_smul' t x := by simp [smul_add]

variable (E : Split d r n)

def block (a : First r) (c : First n) (b : Lower r n) : First d :=
  (E.trans (triangular a c b)).trans E.symm

theorem block_apply (a : First r) (c : First n) (b : Lower r n) (x : Vec d) :
    E (block E a c b x) = (a (E x).1,b (E x).1 + c (E x).2) :=
  E.apply_symm_apply _

theorem block_eq {a a' : First r} {c c' : First n} {b b' : Lower r n}
    (he : block E a c b = block E a' c' b') : a = a' ∧ c = c' ∧ b = b' := by
  have hh (x : Vec r) (y : Vec n) := congrArg (fun P : First d => E (P (E.symm (x,y)))) he
  simp only [block_apply,LinearEquiv.apply_symm_apply,Prod.mk.injEq] at hh
  exact ⟨LinearEquiv.ext fun x => (hh x 0).1,
    LinearEquiv.ext fun y => by simpa using (hh 0 y).2,
    LinearMap.ext fun x => by simpa using (hh x 0).2⟩

theorem exists_block (P : First d) (a : First r) (hp : ∀ x, (E (P x)).1 = a (E x).1) :
    ∃ c : First n, ∃ b : Lower r n, P = block E a c b := by
  let f := (E.symm.trans P).trans E
  let g := (LinearMap.snd F (Vec r) (Vec n)).comp f.toLinearMap
  let b := g.comp (LinearMap.inl F (Vec r) (Vec n))
  let t := g.comp (LinearMap.inr F (Vec r) (Vec n))
  have hf (x : Vec r × Vec n) : (f x).1 = a x.1 := by
    simpa only [f,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply] using hp (E.symm x)
  have ht : Function.Injective t := by
    intro x y he
    have hh : f (0,x) = f (0,y) := Prod.ext (by rw [hf,hf]) he
    exact (Prod.mk.inj (f.injective hh)).2
  let c := LinearEquiv.ofBijective t (Finite.injective_iff_bijective.mp ht)
  refine ⟨c,b,LinearEquiv.ext fun x => E.injective ?_⟩
  rw [block_apply]
  apply Prod.ext (hp x)
  have hg : g (E x) = b (E x).1 + c (E x).2 := by
    conv_lhs => rw [show E x = ((E x).1,0) + (0,(E x).2) by simp]
    exact map_add g _ _
  rw [← hg]
  change (E (P x)).2 = (E (P (E.symm (E x)))).2
  rw [LinearEquiv.symm_apply_apply]

structure BlockData (s : Family d e) (E : Split d r n) (a : I → First r) : Prop where
  inj : Function.Injective a
  iff : ∀ P : First d, P ∈ parent s ↔ ∃ i, ∀ x, (E (P x)).1 = a i (E x).1

variable {E} {a : I → First r}

namespace BlockData

variable (D : BlockData s E a)

def element (i : I) (c : First n) (b : Lower r n) : parent s :=
  ⟨block E (a i) c b,(D.iff _).mpr ⟨i,fun x => congrArg Prod.fst (block_apply _ _ _ _ x)⟩⟩

theorem bijective : Function.Bijective
    (fun p : I × First n × Lower r n => D.element p.1 p.2.1 p.2.2) := by
  constructor
  · rintro ⟨i,c,b⟩ ⟨j,f,t⟩ he
    obtain ⟨hi,hc,hb⟩ := block_eq E (show block E (a i) c b = block E (a j) f t from
      congrArg Subtype.val he)
    exact Prod.ext (D.inj hi) (Prod.ext hc hb)
  · rintro ⟨P,hP⟩
    obtain ⟨i,hi⟩ := (D.iff P).mp hP
    obtain ⟨c,b,hb⟩ := exists_block E P (a i) hi
    exact ⟨(i,c,b),Subtype.ext hb.symm⟩

end BlockData

end Gruppen2048.Binary.Third.Wide
