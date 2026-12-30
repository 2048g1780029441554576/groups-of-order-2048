module

public import Gruppen2048.LayerTasks5222
public import Gruppen2048.CubicSolveRank

/-! Dünn besetzte Rahmen. Die Koordinaten der Kreuzterme werden nur
über die tatsächlich belegten Paare summiert. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Sparse

open Third Third.Pairing

variable {d e h k : ℕ}

abbrev Rows (d e : ℕ) := Fin e → List (Pair d)

def entry (ps : List (Pair d)) (p : Pair d) : F :=
  ps.foldr (fun q v => (if p = q then 1 else 0) + v) 0

def evalRow (ps : List (Pair d)) (x y : Vec d) : F :=
  ps.foldr (fun q v => x q.val.1 * y q.val.2 + v) 0

def ev (r : Rows d e) (x y : Vec d) : Vec e := fun i => evalRow (r i) x y

theorem entry_sum (ps : List (Pair d)) (x y : Vec d) :
    (∑ p : Pair d, (x p.val.1 * y p.val.2) * entry ps p) = evalRow ps x y := by
  induction ps with
  | nil => simp [entry,evalRow]
  | cons q ps ih =>
    simp only [entry,evalRow,List.foldr_cons,mul_add,Finset.sum_add_distrib] at *
    rw [ih]
    simp

def fam (r : Rows d e) (p : Fin e → Pair d)
    (hp : ∀ i j, entry (r i) (p j) = if i = j then 1 else 0) : Family d e := by
  refine ⟨fun i => entry (r i),Fintype.linearIndependent_iff.mpr ?_⟩
  intro g hg j
  have hh := congrFun hg (p j)
  simpa [Finset.sum_apply,Pi.smul_apply,hp] using hh

theorem cross_ev (r : Rows d e) (p : Fin e → Pair d) (hp) (x y) :
    cross (fam r p hp) x y = ev r x y := by
  funext i
  rw [cross,Finset.sum_apply]
  exact entry_sum (r i) x y

def constraint (cr : Vec d → Vec d → Vec e) (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h)
    (x y : Vec d) := S (cr x y + cr y x) + (B x (cr x y + cr y x) + B y (cr x x))

theorem compatible {s : Family d e} (cr : Vec d → Vec d → Vec e)
    (he : ∀ x y, cross s x y = cr x y) (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h)
    (ht : ∀ (x : Fin (2^d)) (j : Fin d) (i : Fin h),
      constraint cr S B (unpack d x.val) (unit j) i = 0) : Compatible s S B := by
  intro x y
  obtain ⟨u,rfl⟩ := (unpack_bijective d).2 x
  let x := unpack d u.val
  let f : Vec d →+ Vec h := {
    toFun := constraint (cross s) S B x
    map_zero' := by simp [constraint,cross]
    map_add' := by
      intro a b
      simp only [constraint,cross_split_left,cross_split_right,map_add,LinearMap.add_apply]
      abel }
  change f y = 0
  rw [← vec_units y,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases scalar_cases (y j) with hj|hj
  · rw [hj,zero_smul,map_zero]
  · rw [hj,one_smul]
    change constraint (cross s) S B x (unit j) = 0
    rw [funext fun a => funext (he a)]
    exact funext (ht u j)

theorem full (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h)
    (ht : ∀ i, ∃ w x v, S w + B x v = unit i) : Full S B := by
  let R := AddSubgroup.closure (Set.range S ∪ {z | ∃ x w, B x w = z})
  refine top_unique fun v _ => ?_
  change v ∈ R
  rw [← vec_units v]
  refine R.sum_mem fun i _ => ?_
  rcases scalar_cases (v i) with hi|hi
  · rw [hi,zero_smul]; exact R.zero_mem
  · rw [hi,one_smul]
    obtain ⟨w,x,z,h⟩ := ht i
    rw [← h]
    exact R.add_mem (AddSubgroup.subset_closure (Or.inl ⟨w,rfl⟩))
      (AddSubgroup.subset_closure (Or.inr ⟨x,z,rfl⟩))

theorem laws {s : Family d e} (cr : Vec d → Vec d → Vec e)
    (he : ∀ x y, cross s x y = cr x y) (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h)
    (T : Vec h →ₗ[F] Vec k) (C : ActionData d h k) (D : ActionData e e k)
    (halt : ∀ (w : Fin (2^e)) i, D (unpack e w.val) (unpack e w.val) i = 0)
    (ht : ∀ (x : Fin (2^d)) (w : Fin (2^e)) (i : Fin k),
      let v := unpack d x.val
      let y := unpack e w.val
      C v (S y) i = T (B v y) i ∧ D (cr v v) y i = (T (B v y) + C v (B v y)) i) :
    Equations s S B T C D := by
  constructor
  · intro w
    obtain ⟨a,rfl⟩ := (unpack_bijective e).2 w
    exact funext (halt a)
  · intro v w
    obtain ⟨a,rfl⟩ := (unpack_bijective d).2 v
    obtain ⟨b,rfl⟩ := (unpack_bijective e).2 w
    exact funext fun i => (ht a b i).1
  · intro v w
    obtain ⟨a,rfl⟩ := (unpack_bijective d).2 v
    obtain ⟨b,rfl⟩ := (unpack_bijective e).2 w
    rw [quad,he]
    exact funext fun i => (ht a b i).2

end Gruppen2048.Binary.Fourth.Layer.Sparse
