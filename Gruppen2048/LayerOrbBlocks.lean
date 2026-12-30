module

public import Gruppen2048.LayerOrbPartition
public import Gruppen2048.CubicSupportOrbit

/-! Klassenfunktionen auf Blockgruppen. Die Summe über den unteren
Block ist in beiden Diagonalmatrizen einzeln konjugationsinvariant. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Wide Third.Wide.Three Third.Support Third.Pairing

abbrev Mat := List ℕ

variable {r n d : ℕ}

noncomputable def mat (r : ℕ) (u : Mat) : First r := Third.Support.pick r u

theorem enc {u : Mat} (h : GoodMatrix r u) : Encodes (mat r u) u := by
  obtain ⟨P,hP⟩ := exists_basis h
  rwa [mat,pick_eq hP]

theorem enc_inj {a : First r} {u v : Mat} (hu : Encodes a u) (hv : Encodes a v) : u = v := by
  apply List.ext_getElem (hu.1.trans hv.1.symm)
  intro j hj hk
  let i : Fin r := ⟨j,hj.trans_eq hu.1⟩
  have he := (hu.2.2 i).symm.trans (hv.2.2 i)
  change unpack r u[j]! = unpack r v[j]! at he
  rw [getElem!_pos u j hj,getElem!_pos v j hk] at he
  exact unpack_inj (hu.2.1 _ (List.getElem_mem hj)) (hv.2.1 _ (List.getElem_mem hk)) he

def Front (H : Subgroup (First (r+n))) (us : List Mat) : Prop :=
  ∀ P, P ∈ H ↔ ∃ u ∈ us, ∀ x, (coords r n (P x)).1 = mat r u (coords r n x).1

variable {H : Subgroup (First (r+n))} {us : List Mat} {f : First (r+n) → ℕ}

theorem Front.mem (h : Front (r := r) (n := n) H us) {u : Mat} (hu : u ∈ us)
    (c : First n) (b : Wide.Lower r n) : block (coords r n) (mat r u) c b ∈ H :=
  (h _).mpr ⟨u,hu,fun x => congrArg Prod.fst (block_apply _ _ _ _ x)⟩

theorem Front.one (h : Front (r := r) (n := n) H us) (c : First n) (b : Wide.Lower r n) :
    block (coords r n) 1 c b ∈ H := by
  obtain ⟨u,hu,he⟩ := (h 1).mp (H.one_mem)
  exact (h _).mpr ⟨u,hu,fun x => by rw [block_apply]; exact he x⟩

noncomputable def subtotal (f : First (r+n) → ℕ) (a : First r) (c : First n) :=
  let := Fintype.ofFinite (Wide.Lower r n)
  ∑ b : Wide.Lower r n, f (block (coords r n) a c b)

theorem block_change {a a' t : First r} {c c' z : First n} {b b' y : Wide.Lower r n}
    (ha : a*t = t*a') (hc : c*z = z*c')
    (hb : b.comp t.toLinearMap + c.toLinearMap.comp y =
      y.comp a'.toLinearMap + z.toLinearMap.comp b') :
    block (coords r n) a c b * block (coords r n) t z y =
      block (coords r n) t z y * block (coords r n) a' c' b' := by
  apply LinearEquiv.ext
  intro x
  apply (coords r n).injective
  simp only [mul_apply_eq_comp,block_apply,map_add]
  refine Prod.ext (DFunLike.congr_fun ha _) ?_
  rw [← add_assoc,← add_assoc]
  exact congrArg₂ (· + ·) (LinearMap.congr_fun hb _) (DFunLike.congr_fun hc _)

def pre (t : First r) : Equiv.Perm (Wide.Lower r n) where
  toFun b := b.comp t.toLinearMap
  invFun b := b.comp t.symm.toLinearMap
  left_inv b := LinearMap.ext fun x => congrArg b (t.apply_symm_apply x)
  right_inv b := LinearMap.ext fun x => congrArg b (t.symm_apply_apply x)

theorem subtotal_left (hf : Invariant H f) {a a' t : First r} (c : First n)
    (ht : block (coords r n) t 1 0 ∈ H) (ha : a*t = t*a') :
    subtotal f a c = subtotal f a' c := by
  let := Fintype.ofFinite (Wide.Lower r n)
  unfold subtotal
  rw [← Equiv.sum_comp (pre t) (fun b => f (block (coords r n) a' c b))]
  refine Finset.sum_congr rfl fun b _ => hf _ _ _ ht (block_change ha (by simp) ?_)
  rw [LinearMap.comp_zero,LinearMap.zero_comp,zero_add,add_zero]
  rfl

theorem subtotal_right (hf : Invariant H f) (a : First r) {c c' z : First n}
    (ht : block (coords r n) 1 z 0 ∈ H) (hc : c*z = z*c') :
    subtotal f a c = subtotal f a c' := by
  let := Fintype.ofFinite (Wide.Lower r n)
  unfold subtotal
  rw [← Equiv.sum_comp (BlockData.leftChange z) (fun b => f (block (coords r n) a c b))]
  refine Finset.sum_congr rfl fun b _ => hf _ _ _ ht (block_change (by simp) hc ?_)
  rw [LinearMap.comp_zero,LinearMap.zero_comp,zero_add,add_zero]
  rfl

theorem block_sum [Finite H] (h : Front (r := r) (n := n) H us)
    (hu : ∀ u ∈ us, GoodMatrix r u) (hn : us.Nodup) (f : First (r+n) → ℕ) :
    total H f = (us.map fun u => let := bases n
      (∑ c : First n, subtotal f (mat r u) c)).sum := by
  let := bases n
  let := Fintype.ofFinite (Wide.Lower r n)
  let := Fintype.ofFinite H
  let g (x : Fin us.length × First n × Wide.Lower r n) : H :=
    ⟨_,h.mem (List.get_mem us x.1) x.2.1 x.2.2⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨i,c,b⟩ ⟨j,z,y⟩ he
      obtain ⟨hi,hc,hb⟩ := block_eq (coords r n) (a := mat r (us.get i))
        (a' := mat r (us.get j)) (c := c) (c' := z) (b := b) (b' := y)
        (congrArg Subtype.val he)
      have hh := enc (hu _ (us.get_mem i))
      rw [hi] at hh
      exact Prod.ext ((List.nodup_iff_injective_get.mp hn) (enc_inj hh
        (enc (hu _ (us.get_mem j))))) (Prod.ext hc hb)
    · rintro ⟨P,hP⟩
      obtain ⟨u,hum,hx⟩ := (h P).mp hP
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hum
      obtain ⟨c,b,rfl⟩ := exists_block _ P _ hx
      exact ⟨(i,c,b),rfl⟩
  rw [total,← Equiv.sum_comp (Equiv.ofBijective g hg) (fun P : H => f P.val),
    Fintype.sum_prod_type,list_sum_fin]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _

#print axioms block_sum
#print axioms subtotal_left
#print axioms subtotal_right

end Gruppen2048.Binary.Fourth.Layer.Orb
