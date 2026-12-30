module

public import Gruppen2048.LayerLinearTop

/-! Eine Invariante der markierten Erweiterung. Die Urbilder der
Involutionen des Elternteils sollen mit allen Elementen kommutieren.
In der Nullklasse verlangen wir dies für den ganzen Elternteil. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

def Quiet (full : Prop) (p : Fourth.Label d e h k) :=
  ∀ u v : Parent p, full ∨ u*u = 1 →
    u*v = v*u ∧ (p.2.val u v).toAdd = (p.2.val v u).toAdd

theorem Quiet.map {p q : Fourth.Label d e h k} {P : First d} {full : Prop}
    (h : Quiet full p) (e : Step p q P) : Quiet full q := by
  obtain ⟨i,U,_,he⟩ := (step_gap _ _ _).mp e
  intro u v hu
  obtain ⟨x,rfl⟩ := i.surjective u
  obtain ⟨y,rfl⟩ := i.surjective v
  obtain ⟨hm,hc⟩ := h x y (hu.imp_right fun hx => i.injective (by rw [map_mul,hx,map_one]))
  refine ⟨by rw [← map_mul,← map_mul,hm],?_⟩
  obtain ⟨b,hb⟩ := he
  have hh := (hb x y).trans (hb y x).symm
  have hf : p.2.val x y = p.2.val y x := Multiplicative.toAdd.injective hc
  simp only [adjust,gap,hm,hf] at hh
  exact sub_right_inj.mp (add_right_cancel (show _ + b (y*x) = _ + b (y*x) from by
    exact sub_left_inj.mp (sub_left_inj.mp (show _ - b x - b y = _ - b x - b y from
      hh.trans (by abel)))))

namespace Chart

variable {G H : Type} [Group G] [Group H] (D : Chart G H h)

theorem ext_elt {x y : G} (hp : D.π x = D.π y) (hz : D.z x = D.z y) : x = y := by
  rw [← D.split x,← D.split y,hp,hz]

theorem square_one (x : G) : x*x = 1 ↔ D.π x * D.π x = 1 ∧ D.factor (D.π x) (D.π x) = 0 := by
  have he : D.z (x*x) = D.factor (D.π x) (D.π x) := by rw [D.z_mul,twice,zero_add]
  constructor
  · intro hx
    rw [← map_mul,← he,hx,map_one,D.z_one]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h1,h2⟩
    exact D.ext_elt (by rw [map_mul,h1,map_one]) (by rw [he,h2,D.z_one])

theorem commute_pair (x y : G) (hm : D.π x * D.π y = D.π y * D.π x) :
    x*y = D.j (D.factor (D.π x) (D.π y) - D.factor (D.π y) (D.π x)) * (y*x) := by
  apply D.ext_elt
  · rw [map_mul,map_mul,D.ker,one_mul,map_mul,hm]
  · rw [D.coord,D.z_mul,D.z_mul]
    abel

theorem commute_iff (x y : G) (hm : D.π x * D.π y = D.π y * D.π x) :
    x*y = y*x ↔ D.factor (D.π x) (D.π y) = D.factor (D.π y) (D.π x) := by
  constructor
  · intro h
    have hh := congrArg D.z h
    rw [D.z_mul,D.z_mul,add_comm (D.z x)] at hh
    exact add_left_cancel hh
  · intro h
    rw [D.commute_pair x y hm,h,sub_self,D.zero,one_mul]

end Chart

namespace Start

variable (o : Start r) (x : Lower r) (p : Pair d → Vec k)

noncomputable def lifted (u v : Twist A.s) :=
  o.cap x u v + carrierInc r.T (bil p u.2 v.2)

theorem lifted_law : System r (o.g+x.val.1) (o.lifted x p) := by
  have hh : o.lifted x p = vary r o.t x.val.1 (piece r (x,p)) := by
    funext u v
    simp only [lifted,cap,vary,piece,topAdd,map_add,add_assoc]
    rfl
  rw [hh]
  exact (vary_iff o.law _ _).mpr (piece_law (x,p))

theorem lifted_pack : o.cocycle (x,p) =
    (parent A (o.g+x.val.1)).pack (first A.s) r.T r.C (o.lifted x p) := by
  funext u v
  rw [o.top_add (x,0),o.cap_eq]
  exact (Chart.pack_add _ _ _ _ (o.cap x) (fun u v => bil p u.2 v.2) u v).symm

private theorem sub_cancel {M : Type} [AddCommGroup M] {x y a b c : M}
    (h : x + c - a - b = y + c - b - a) : x = y := by
  rw [sub_sub,sub_sub,add_comm b a] at h
  exact add_right_cancel (sub_left_inj.mp h)

theorem quiet_iff (hm : ∀ u v : Twist A.s, u*v = v*u) (hc : r.C = 0) (full : Prop) :
    Quiet full (o.raw (x,p)).val ↔
      ∀ u v : Twist A.s, full ∨ (u*u = 1 ∧ (parent A (o.g+x.val.1)).factor u u = 0) →
        o.lifted x p u v = o.lifted x p v u := by
  let D := parent A (o.g+x.val.1)
  have he (u v : o.GroupAt x) :
      (u*v = v*u ∧ o.cocycle (x,p) u v = o.cocycle (x,p) v u) ↔
        o.lifted x p (D.π u) (D.π v) = o.lifted x p (D.π v) (D.π u) := by
    rw [o.lifted_pack]
    have h1 := (o.lifted_law x p).core_pack u v
    have h2 := (o.lifted_law x p).core_pack v u
    constructor
    · rintro ⟨ha,hb⟩
      rw [← h1,← h2,Chart.core,Chart.core,ha,hb,hc]
      simp only [LinearMap.zero_apply,map_zero]
      abel
    · intro h
      have hh := congrArg (carrierProj r.T) h
      rw [(o.lifted_law x p).proj,(o.lifted_law x p).proj] at hh
      have hu := (D.commute_iff u v (hm _ _)).mpr hh
      refine ⟨hu,?_⟩
      apply carrierInc_injective r.T
      have hb := h1.trans (h.trans h2.symm)
      have hz (x : Vec d) (y : Vec _) : carrierInc r.T (r.C x y) = 0 := by
        rw [hc,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
      rw [Chart.core,Chart.core,hu,hz,hz,sub_zero,sub_zero] at hb
      exact sub_cancel hb
  change (∀ u v : o.GroupAt x, full ∨ u*u = 1 → u*v = v*u ∧
    additive (A:=A) (g:=o.g+x.val.1) (o.raw (x,p)).val.2 u v =
      additive (A:=A) (g:=o.g+x.val.1) (o.raw (x,p)).val.2 v u) ↔ _
  rw [o.raw_eq (x,p)]
  constructor
  · intro h u v hu
    have hh := (he (D.s u) (D.s v)).mp (h _ _ (by rw [D.square_one,D.sec]; exact hu))
    rw [D.sec,D.sec] at hh
    exact hh
  · intro h u v hu
    exact (he u v).mpr (h _ _ (by rwa [D.square_one] at hu))

#print axioms quiet_iff
#print axioms Quiet.map

end Start
end Gruppen2048.Binary.Fourth.Layer
