module

public import Gruppen2048.LayerChange

/-! Der Wechsel auf H induziert den geforderten Isomorphismus auf
dem Elternteil und einen Korand zwischen den gepackten Faktoren. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Pairing

variable {G G' H : Type} [Group G] [Group G'] [Group H] {d e h k : ℕ}

theorem Chart.realize_linear (D : Chart G H h) (E : Chart G' H h) (j : H ≃* H)
    (Z : First h) (w : H → Vec h)
    (hw : ∀ x y, Z (D.factor x y) + w (x*y) = w x + w y + E.factor (j x) (j y)) :
    ∃ i : G ≃* G', (∀ x, E.π (i x) = j (D.π x)) ∧ ∀ x, E.z (i x) = Z (D.z x) + w (D.π x) := by
  let f (x : G) := E.j (Z (D.z x) + w (D.π x)) * E.s (j (D.π x))
  let g (x : G') := D.j (Z.symm (E.z x - w (j.symm (E.π x)))) * D.s (j.symm (E.π x))
  have hπ (x) : E.π (f x) = j (D.π x) := by simp [f,E.ker,E.sec]
  have hz (x) : E.z (f x) = Z (D.z x) + w (D.π x) := by simp [f,E.coord,E.norm]
  have hi (x) : g (f x) = x := by simp [g,hπ,hz,D.split]
  have hj (x) : f (g x) = x := by simp [f,g,D.ker,D.sec,D.coord,D.norm,E.split]
  have hm (x y) : f (x*y) = f x * f y := by
    apply E.ext_elt
    · simp only [map_mul,hπ]
    · rw [hz,D.z_mul,map_mul,E.z_mul,hz,hz,hπ,hπ,map_add,map_add,add_assoc _ (Z (D.factor _ _)),hw]
      abel
  exact ⟨{ toFun := f, invFun := g, left_inv := hi, right_inv := hj, map_mul' := hm },hπ,hz⟩

namespace Change

variable {A : Datum d e h} {r : Next A k} {b : Change r}
    {D : Chart G (Twist A.s) h} {E : Chart G' (Twist A.s) h}
    {t u : Sheet r} {f : Gauge r} {i : G ≃* G'}
    (he : b.Rel t u f) (ht : D.Output (first A.s) r.T r.C 0 t)
    (hu : E.Output (first A.s) r.T r.C 0 u)
    (hπ : ∀ x, E.π (i x) = b.j (D.π x))
    (hz : ∀ x, E.z (i x) = b.Z (D.z x) + carrierProj r.T (f (D.π x)))

include hz in
theorem core_difference (x : G) : ∃ v, carrierInc r.T v =
    b.L (D.sectionZ r.T x) + f (D.π x) - E.sectionZ r.T (i x) := by
  apply (carrier_exact r.T _).mp
  rw [map_sub,map_add,b.proj,D.section_proj,E.section_proj,hz,sub_self]

include he ht hu hπ hz in
theorem Rel.packed :
    Exact (fun x y => lin b.U (D.pack (first A.s) r.T r.C t x y) -
      E.pack (first A.s) r.T r.C u (i x) (i y)) := by
  choose v hv using core_difference hz
  refine ⟨v,fun x y => carrierInc_injective r.T ?_⟩
  have ha := congrArg b.L (ht.core_pack x y)
  have hc := hu.core_pack (i x) (i y)
  simp only [Chart.core,first,map_sub,map_add,b.inc,b.action] at ha
  simp only [Chart.core,first,← map_mul i,hπ,b.fst,hz,map_add] at hc
  rw [adjust,map_sub,map_sub,map_add,map_sub,hv,hv,hv,map_zero,map_mul D.π,he,
    b.act_eq,← ha,← hc]
  abel

variable {o : Start r} {x y : Lower r} {p q : Pair d → Vec k}

theorem Rel.step (he : b.Rel (o.lifted x p) (o.lifted y q) f) :
    Step (o.raw (x,p)).val (o.raw (y,q)).val b.P := by
  let D := parent A (o.g+x.val.1)
  let E := parent A (o.g+y.val.1)
  obtain ⟨j,hj,hz⟩ := D.realize_linear E b.j b.Z (fun u => carrierProj r.T (f u))
    (he.factor (o.lifted_law x p) (o.lifted_law y q))
  refine (step_gap _ _ _).mpr ⟨j,b.U,fun z => ?_,?_⟩
  · exact (congrArg Prod.snd (hj z)).trans (b.fst _)
  · change Exact (fun u v =>
      lin b.U (additive (A:=A) (g:=o.g+x.val.1) (o.raw (x,p)).val.2 u v) -
        additive (A:=A) (g:=o.g+y.val.1) (o.raw (y,q)).val.2 (j u) (j v))
    rw [o.raw_eq (x,p),o.raw_eq (y,q),o.lifted_pack,o.lifted_pack]
    exact he.packed (o.lifted_law x p) (o.lifted_law y q) hj hz

#print axioms Rel.step

end Change
end Gruppen2048.Binary.Fourth.Layer
