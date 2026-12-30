module

public import Gruppen2048.LayerZOrbit

/-! Transport durch einen festen Elternisomorphismus in Koordinaten
der mittleren Gruppe. Der Versatz w braucht kein Homomorphismus zu sein. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {G G' H : Type} [Group G] [Group G'] [Group H] {d h k : ℕ}

structure Above (D : Chart G H h) (E : Chart G' H h) (i : G ≃* G')
    (j : H ≃* H) (w : H → Vec h) : Prop where
  down : ∀ x, E.π (i x) = j (D.π x)
  coord : ∀ x, E.z (i x) = D.z x + w (D.π x)

variable {D : Chart G H h} {E : Chart G' H h} {i : G ≃* G'}
    {j : H ≃* H} {w : H → Vec h}

namespace Above

theorem zero (hi : Above D E i j w) : w 1 = 0 := by
  simpa only [map_one,D.z_one,E.z_one,zero_add] using (hi.coord 1).symm

theorem shift (hi : Above D E i j w) (x y : H) :
    D.factor x y + w (x*y) = w x + w y + E.factor (j x) (j y) := by
  have he := hi.coord (D.s x * D.s y)
  rw [map_mul,E.z_mul,hi.down,hi.down,hi.coord,hi.coord,D.norm,D.norm,zero_add,zero_add,
    map_mul,D.sec,D.sec] at he
  exact he.symm

variable (T : Vec h →ₗ[F] Vec k) (ν : H → Vec d) (C : ActionData d h k)
    (t u : H → H → Third.Carrier T)

def liftW (w : H → Vec h) (x : H) := carrierPair T (w x) 0

def residue (j : H ≃* H) (w : H → Vec h) (x y : H) :=
  t x y - u (j x) (j y) - carrierInc T (C (ν x) (w y)) +
    liftW T w (x*y) - liftW T w x - liftW T w y

variable {T ν C t u} (hi : Above D E i j w)
    (ht : D.Output ν T C 0 t) (hu : E.Output ν T C 0 u)
    (hj : ∀ x, ν (j x) = ν x)

include hi ht hu in
theorem residue_proj (x y : H) :
    carrierProj T (residue T ν C t u j w x y) = 0 := by
  have hp (x) : carrierProj T (liftW T w x) = w x := rfl
  have hz (v) : carrierProj T (carrierInc T v) = 0 := rfl
  simp only [residue,map_sub,map_add,ht.proj,hu.proj,hp,hz,sub_zero]
  rw [sub_add_eq_add_sub,hi.shift,add_sub_cancel_right]
  abel

include hi in
theorem compensator (T : Vec h →ₗ[F] Vec k) :
    ∃ b : G → Vec k, ∀ x, E.sectionZ T (i x) =
      D.sectionZ T x + liftW T w (D.π x) + carrierInc T (b x) := by
  have hex (x) : ∃ v, carrierInc T v =
      E.sectionZ T (i x) - (D.sectionZ T x + liftW T w (D.π x)) := by
    apply (carrier_exact T _).mp
    rw [map_sub,map_add,D.section_proj,E.section_proj,hi.coord]
    exact sub_self _
  choose b hb using hex
  exact ⟨b,fun x => by rw [hb,add_sub_cancel]⟩

include hi ht hu hj in
theorem gap_pull :
    ∃ (a : H → H → Vec k) (b : G → Vec k),
      (∀ x y, carrierInc T (a x y) = residue T ν C t u j w x y) ∧
      ∀ x y, D.pack ν T C t x y - E.pack ν T C u (i x) (i y) =
        adjust (fun p q => a (D.π p) (D.π q)) b x y := by
  choose a ha using fun x y => (carrier_exact T _).mp (hi.residue_proj ht hu x y)
  obtain ⟨b,hb⟩ := hi.compensator T
  refine ⟨a,b,ha,fun x y => carrierInc_injective T ?_⟩
  have hf := ht.core_pack x y
  have hg := hu.core_pack (i x) (i y)
  rw [Chart.core,← map_mul i,hi.down,hi.down,hj,hb,hb,hb,hi.coord,map_add (C _),map_add,
    map_mul D.π] at hg
  rw [Chart.core] at hf
  simp only [adjust,map_sub,map_add,ha,residue,← hf,← hg]
  abel

end Above
end Gruppen2048.Binary.Fourth.Layer
