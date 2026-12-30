module

public import Gruppen2048.LayerOrbSpace
public import Gruppen2048.CubicWideQuotient

/-! Vollständigkeit schichtweise, mit frei wählbaren Vertretern der
mittleren Räume. Erfasst auch Rahmen ohne realisierbaren Start. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Wide

variable {d e h k n : ℕ} {I : Type} {a : I → Frame d e h k} {A B : Datum d e h}

def Above (a : I → Frame d e h k) (A : Datum d e h) : Prop :=
  ∀ r : Next A k, ∃ i P, Link ⟨A,r⟩ (a i) P

def Over (a : I → Frame d e h k) (s : Family d e) : Prop :=
  ∀ U : Planes s h, Above a (datum U)

theorem Above.of_dim (i : I) (hd : Module.finrank F (allowed (a i).1) ≤ k) :
    Above a (a i).1 :=
  fun b => ⟨i,1,unique b (a i).2 hd⟩

theorem Above.empty (hd : Module.finrank F (allowed A) < k) : Above a A :=
  fun b => False.elim (Nat.not_le_of_lt hd (enough b))

theorem Above.transport (hb : Above a B) {g : Changes3 d e h} (p : A.Admits B g) :
    Above a A := by
  rcases g with ⟨P,Q,Z⟩
  intro r
  have ps : B.Admits A (P⁻¹,Q⁻¹,Z⁻¹) := p.symm
  obtain ⟨i,T,ht⟩ := hb (pull ps r)
  exact ⟨i,_,(pull_link ps r).symm.trans ht⟩

theorem Above.replace {s : Family d e} {U : Planes s h} (p : SolvePairs s h)
    (hp : solveRange p = U.val) (hup : Above a (ofPair p)) :
    Above a (datum U) := by
  obtain ⟨Z,hS,hB⟩ := (solveRange_eq_iff (pair U) p).mp ((pair_range U).trans hp.symm)
  exact hup.transport (g := (1,1,Z)) ⟨fun _ => rfl,hS,hB⟩

theorem Over.full (ha : Above a A) (hd : Module.finrank F (solveSpace A.s) = h) :
    Over a A.s := by
  let p : SolvePairs A.s h := ⟨(A.S,A.B),A.ok,A.full⟩
  have ht (U : Planes A.s h) : U.val = ⊤ := by
    let : AddCommGroup (solveSpace A.s) :=
      @Submodule.addCommGroup F (Scalars d e) _ Prod.instAddCommGroup _ (solveSpace A.s)
    apply Submodule.eq_of_le_of_finrank_le (S₁ := U.val) le_top
    rw [finrank_top,hd,U.property]
  intro U
  exact Above.replace p ((ht ⟨_,solveRange_finrank p⟩).trans (ht U).symm) ha

theorem Over.seven {s : Family d 2} {a : I → Frame d 2 2 k} (R : Shared s)
    (hd : Module.finrank F (solveSpace s) = 3)
    (hs : ∀ i, Above a (Two.slice R i)) : Over a s := by
  intro U
  obtain ⟨i,rfl⟩ := (Two.plane_all R hd).2 U
  exact Above.replace (Two.pick R i) rfl (hs i)

theorem Over.transport {s : Family d e} (hs : Over a s) (P : First d)
    (he : movedSpace P (middleSpace s) = middleSpace A.s) : Above a A := by
  obtain ⟨Q,hQ⟩ := (middle_match_iff _ _ _).mp he
  obtain ⟨U,_,hp⟩ := lift_parent s A P Q hQ
  exact (hs U).transport hp.symm

/-- Sind n Vertreter getrennt und gibt es eine Überdeckung mit n
Zeilenräumen, darf man ohne explizite Rücktransformation umindizieren. -/
theorem reindex_middle (E : Fin n → Submodule F (Coeffs d)) (b : Fin n → Datum d e h)
    (hc : ∀ D : Datum d e h, ∃ i P, movedSpace P (middleSpace D.s) = E i)
    (hs : ∀ i j P, movedSpace P (middleSpace (b i).s) = middleSpace (b j).s → i = j)
    (D : Datum d e h) : ∃ i P, movedSpace P (middleSpace (b i).s) = middleSpace D.s := by
  choose f R hr using fun i => hc (b i)
  have link (i : Fin n) (B : Datum d e h) (T : First d)
      (ht : movedSpace T (middleSpace B.s) = E (f i)) :
      movedSpace (T⁻¹ * R i) (middleSpace (b i).s) = middleSpace B.s := by
    rw [movedSpace_mul,hr,← ht,← movedSpace_mul,inv_mul_cancel,movedSpace_one]
  have hi : Function.Injective f := by
    intro i j h
    exact hs i j _ (link i (b j) (R j) ((hr j).trans (congrArg E h.symm)))
  obtain ⟨j,T,hT⟩ := hc D
  obtain ⟨i,rfl⟩ := Finite.injective_iff_surjective.mp hi j
  exact ⟨i,_,link i D T hT⟩

#print axioms Over.seven
#print axioms Over.full
#print axioms reindex_middle

end Gruppen2048.Binary.Fourth.Layer.Orb
