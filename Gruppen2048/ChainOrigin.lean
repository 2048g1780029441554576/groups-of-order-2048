module

public import Gruppen2048.ChainFlat

/-! # Der natürliche Ursprung

Zwischen flachen Daten verschiebt ein Link die Diagonale von `top` auf R = ker act
nur um Funktionen ψ(form) + m + C m. Die Faser über festen linearen Daten hat
damit einen Nullpunkt, der unter allen Isomorphismen erhalten bleibt. -/

@[expose] public section

namespace Gruppen2048.Chain

open Gruppen2048.Binary (Vec)

variable {d k : ℕ}

theorem extend_sub (S : Submodule F2 (Vec d)) (q : Vec d → F2)
    (hq : ∀ u ∈ S, ∀ v ∈ S, q (u+v) = q u + q v) :
    ∃ l : Vec d →+ F2, ∀ v ∈ S, l v = q v := by
  have q0 : q 0 = 0 := by
    have := hq 0 S.zero_mem 0 S.zero_mem
    rw [add_zero] at this; exact left_eq_add.mp this
  let f : S →ₗ[F2] F2 := (AddMonoidHom.mk' (fun v : S => q v) (fun u v => hq _ u.2 _ v.2)).toZModLinearMap 2
  obtain ⟨l,hl⟩ := f.exists_extend
  exact ⟨l.toAddMonoidHom,fun v hv => LinearMap.congr_fun hl ⟨v,hv⟩⟩

namespace Datum

/-- Die Verschiebungen auf R. -/
def Slack (D : Datum (Vec d) (Vec k)) (f : Vec d → F2) : Prop :=
  ∃ (ψ : Vec k →+ F2) (m : Vec d →+ F2), ∀ v ∈ D.still, f v = ψ (D.form v v) + m v + D.sign v * m v

variable {D : Datum (Vec d) (Vec k)}

theorem Slack.add {f g : Vec d → F2} (hf : D.Slack f) (hg : D.Slack g) :
    D.Slack (fun v => f v + g v) := by
  obtain ⟨a,m,h⟩ := hf
  obtain ⟨b,n,h'⟩ := hg
  refine ⟨a+b,m+n,fun v hv => ?_⟩
  change f v + g v = a (D.form v v) + b (D.form v v) + (m v + n v) + D.sign v * (m v + n v)
  rw [h v hv,h' v hv]; ring

theorem Slack.congr {f g : Vec d → F2} (hf : D.Slack f) (h : ∀ v ∈ D.still, g v = f v) : D.Slack g := by
  obtain ⟨a,m,hm⟩ := hf
  exact ⟨a,m,fun v hv => (h v hv).trans (hm v hv)⟩

/-- Das Produkt C τ ist auf R eine Verschiebung. -/
theorem slack_product (hD : D.Closed) (hP : D.Proper) : D.Slack (fun v => D.tau v * D.sign v) := by
  obtain ⟨x,hx,hx1⟩ := hP.root
  let m : Vec d →+ F2 := D.mid x + D.mid.flip x + (AddMonoidHom.mulLeft (D.tau x)).comp D.root
  refine ⟨D.act x,m,fun v hv => ?_⟩
  have h1 := hD.law x v
  have h2 : D.act v (D.form x v + D.form v x) = 0 := hv _
  rw [h2,hx,hx1] at h1
  change D.tau v * D.sign v = D.act x (D.form v v) + (D.mid x v + D.mid v x + D.tau x * D.root v)
    + D.sign v * (D.mid x v + D.mid v x + D.tau x * D.root v)
  revert h1
  generalize D.mid x v = a; generalize D.mid v x = b; generalize D.mid v v = c
  generalize D.sign v = s; generalize D.tau v = t; generalize D.tau x = t'
  generalize D.root v = r; generalize D.act x (D.form v v) = i
  intro h1
  have two : (2 : F2) = 0 := by decide
  have sqr : ∀ y : F2, y * y = y := by decide
  linear_combination h1 + t' * sqr r - (t*r + (a+b) + s*(a+b) + t'*(r+s)*r + i) * two

end Datum

namespace Link

variable {D D' : Datum (Vec d) (Vec k)}

theorem act_zero (L : Link 0 D D') {v : Vec d} (hv : v ∈ D.still) (w : Vec k) : D'.act (L.g v) w = 0 := by
  obtain ⟨y,rfl⟩ := Finite.injective_iff_surjective.mp L.phi_injective w
  rw [L.act]; exact hv y

theorem still_iff (L : Link 0 D D') (v : Vec d) : L.g v ∈ D'.still ↔ v ∈ D.still :=
  ⟨fun h w => by rw [← L.act]; exact h _,fun h w => L.act_zero h w⟩

theorem whole_zero (L : Link 0 D D') : L.whole 0 = 0 := by
  have h := L.exact 0 0
  simp only [map_zero,add_zero,Datum.carry,Datum.eps,up_zero,mul_zero] at h
  linarith

theorem quarter_zero (L : Link 0 D D') (h1 : D.top 0 0 = 0) (h2 : D'.top 0 0 = 0) : (4:ℤ) ∣ L.quarter 0 := by
  have h := L.close 0 0
  simpa only [map_zero,add_zero,Datum.eps,up_zero,mul_zero,h1,h2,sub_zero,one_mul,zero_mul,zero_add,
    add_sub_cancel_right,AddMonoidHom.zero_apply] using h

/-- Der Zusatz τ·whole ist auf R ein festes Vielfaches von C τ. -/
theorem whole_const (L : Link 0 D D') (hD : D.Closed) (hD' : D'.Closed) (hf : D.Flat) (hf' : D'.Flat) :
    ∃ c : F2, ∀ v ∈ D.still, D'.tau (L.g v) * (L.whole v : F2) = c * (D.tau v * D.sign v) := by
  have ht : ∀ v ∈ D.still, D'.tau (L.g v) = D.tau v := by
    intro v hv
    have := L.tau v 1
    rwa [L.act_zero hv,mul_one,mul_one,add_zero] at this
  have flat : ∀ v ∈ D.still, D.tau v = 1 → D.sign v = 0 → L.whole v = 0 := by
    intro v hv h1 h2
    have h3 := Datum.still_product hD hf hv hv hv
    have h4 := Datum.still_product hD' hf' ((L.still_iff v).mpr hv) ((L.still_iff v).mpr hv) ((L.still_iff v).mpr hv)
    have h5 := L.exact v v
    rw [ht v hv,h1,L.sign,h2] at h4
    rw [h1,h2] at h3
    have sqr : ∀ y : F2, y * y = y := by decide
    rw [add_zero,sqr,one_mul] at h3 h4
    rw [vec_twice,L.whole_zero] at h5
    simp only [Datum.carry,Datum.eps,L.sign,h2,h3,h4,up_zero,mul_zero,zero_mul] at h5
    linarith
  have same : ∀ u ∈ D.still, ∀ v ∈ D.still, D.tau u = 1 → D.tau v = 1 → D.sign u = 1 → D.sign v = 1 →
      L.whole u = L.whole v := by
    intro u hu v hv h1 h2 h3 h4
    have a1 := Datum.still_product hD hf hu hu hv
    have a2 := Datum.still_product hD hf hu hv hu
    have b1 := Datum.still_product hD' hf' ((L.still_iff u).mpr hu) ((L.still_iff u).mpr hu) ((L.still_iff v).mpr hv)
    have b2 := Datum.still_product hD' hf' ((L.still_iff u).mpr hu) ((L.still_iff v).mpr hv) ((L.still_iff u).mpr hu)
    rw [ht u hu,L.sign,h1,h3] at b1
    rw [ht u hu,L.sign,h1,h4] at b2
    rw [h1,h3] at a1
    rw [h1,h4] at a2
    have key : ∀ a b : F2, 1 * ((a+1)*b) = 0 → 1 * ((b+1)*a) = 0 → a = b := by decide
    have c1 := key _ _ a1 a2
    have c2 := key _ _ b1 b2
    have h5 := L.exact u v
    have h7 : L.whole (u+v) = 0 := by
      by_cases h8 : L.whole (u+v) = 0
      · exact h8
      have e1 := L.exact (u+v) (u+v)
      have r1 : D.root (u+v) = 0 := by rw [map_add,c1,CharTwo.add_self_eq_zero]
      have r2 : D'.root (L.g (u+v)) = 0 := by rw [map_add,map_add,c2,CharTwo.add_self_eq_zero]
      have r3 : D.sign (u+v) = 0 := by rw [map_add,h3,h4]; decide
      rw [vec_twice (u+v),L.whole_zero] at e1
      simp only [Datum.carry,Datum.eps,L.sign,r1,r2,r3,up_zero,mul_zero,zero_mul] at e1
      linarith
    have k1 : ∀ a : F2, up (a*a) * (1 - up 1) - up 1 * (1 - up a) * up a = 0 := by decide
    have k2 : (1:ℤ) - 2 * up 1 = -1 := by decide
    simp only [Datum.carry,Datum.eps,L.sign,h3,c1,c2,h7,k1,k2] at h5
    linarith
  by_cases he : ∃ v ∈ D.still, D.tau v = 1 ∧ D.sign v = 1
  · obtain ⟨u,hu,h1,h2⟩ := he
    refine ⟨(L.whole u : F2),fun v hv => ?_⟩
    rw [ht v hv]
    rcases dich (D.tau v) with a | a
    · rw [a]; ring
    rcases dich (D.sign v) with b | b
    · rw [flat v hv a b,b]; simp
    · rw [same v hv u hu a h1 b h2,a,b]; ring
  · refine ⟨0,fun v hv => ?_⟩
    rw [ht v hv]
    rcases dich (D.tau v) with a | a
    · rw [a]; ring
    rcases dich (D.sign v) with b | b
    · rw [flat v hv a b]; simp
    · exact absurd ⟨v,hv,a,b⟩ he

/-- Ein Link zwischen flachen Daten verschiebt die Diagonale von `top` auf R nur um
eine Funktion der Form ψ(form) + m + C m. -/
theorem origin (L : Link 0 D D') (hD : D.Closed) (hP : D.Proper) (hD' : D'.Closed) (hf : D.Flat) (hf' : D'.Flat) :
    D.Slack (fun v => D'.top (L.g v) (L.g v) + D.top v v) := by
  obtain ⟨c,hc⟩ := L.whole_const hD hD' hf hf'
  have hq := L.quarter_zero (hD.left 0) (hD'.left 0)
  have hm' : ∀ u ∈ D.still, ∀ v ∈ D.still, D'.mid (L.g u) (L.g v) = 0 := fun u hu v hv =>
    hf'.flat _ ((L.still_iff u).mpr hu) _ ((L.still_iff v).mpr hv)
  let X : Vec d → F2 := fun v => D'.tau (L.g v) * (L.whole v : F2) + D'.top (L.g v) (L.g v) + D.top v v
    + L.psi (D.form v v)
  have hcl : ∀ v ∈ D.still, (4:ℤ) ∣ up (L.half v) * up (L.half v) - up (D.sign v) * up (L.half v)
      + L.quarter v + D.eps v * L.quarter v - L.quarter 0 + 2 * up (X v) := by
    intro v hv
    have h := L.close v v
    rw [vec_twice,hm' v hv v hv,hf.flat v hv v hv,L.act_zero hv,zero_mul,add_zero,add_zero,up_zero,mul_zero,
      sub_zero,add_zero] at h
    exact h
  have h0 : ∀ v ∈ D.still, D.sign v = 0 → L.half v = 0 ∧ X v = (L.quarter v : F2) := by
    intro v hv hs
    have h := hcl v hv
    simp only [Datum.eps,hs,up_zero] at h
    have hh : L.half v = 0 := by
      rcases dich (L.half v) with a | a
      · exact a
      · rw [a] at h
        have : up 1 = 1 := rfl
        rw [this] at h; omega
    refine ⟨hh,?_⟩
    rw [hh,up_zero] at h
    have h2 : (2:ℤ) ∣ L.quarter v + up (X v) := by omega
    have h3 := (cast_dvd _).mpr h2
    rw [Int.cast_add,up_cast] at h3
    exact (CharTwo.add_eq_zero.mp h3).symm
  have h1 : ∀ v ∈ D.still, D.sign v = 1 → X v = 0 := by
    intro v hv hs
    have h := hcl v hv
    have : up 1 = 1 := rfl
    simp only [Datum.eps,hs,this] at h
    have e : up (L.half v) * up (L.half v) = up (L.half v) := by
      generalize L.half v = a; revert a; decide
    rw [e] at h
    have h2 : (2:ℤ) ∣ up (X v) := by omega
    have h3 := (cast_dvd _).mpr h2
    rwa [up_cast] at h3
  let S : Submodule F2 (Vec d) := D.still ⊓ LinearMap.ker (D.sign.toZModLinearMap 2)
  obtain ⟨m,hm⟩ := extend_sub S (fun v => (L.quarter v : F2)) (by
    intro u hu v hv
    have h := L.close u v
    have hu' : D.sign u = 0 := hu.2
    have hv' : D.sign v = 0 := hv.2
    rw [hm' u hu.1 v hv.1,hf.flat u hu.1 v hv.1,(h0 u hu.1 hu').1] at h
    simp only [Datum.eps,hu',up_zero] at h
    generalize up (_ + _) = Y at h
    have h2 : (2:ℤ) ∣ L.quarter (u+v) - (L.quarter u + L.quarter v) := by omega
    have h3 := (cast_dvd _).mpr h2
    rw [Int.cast_sub,Int.cast_add] at h3
    exact sub_eq_zero.mp h3)
  have hX : D.Slack X := ⟨0,m,fun v hv => by
    change X v = 0 + m v + D.sign v * m v
    rcases dich (D.sign v) with a | a
    · rw [(h0 v hv a).2,hm v ⟨hv,a⟩,a]; ring
    · rw [h1 v hv a,a,one_mul,zero_add,CharTwo.add_self_eq_zero]⟩
  obtain ⟨ψ,n,hn⟩ := Datum.slack_product hD hP
  have hc' : D.Slack (fun v => c * (D.tau v * D.sign v)) :=
    ⟨(AddMonoidHom.mulLeft c).comp ψ,(AddMonoidHom.mulLeft c).comp n,fun v hv => by
      change c * _ = c * ψ (D.form v v) + c * n v + D.sign v * (c * n v)
      have h : D.tau v * D.sign v = _ := hn v hv
      rw [h]; ring⟩
  have hp : D.Slack (fun v => L.psi (D.form v v)) := ⟨L.psi,0,fun v _ => by
    change _ = L.psi (D.form v v) + 0 + D.sign v * 0
    ring⟩
  refine ((hX.add hc').add hp).congr fun v hv => ?_
  change _ = D'.tau (L.g v) * (L.whole v : F2) + D'.top (L.g v) (L.g v) + D.top v v + L.psi (D.form v v)
    + c * (D.tau v * D.sign v) + L.psi (D.form v v)
  rw [hc v hv]
  have two : (2 : F2) = 0 := by decide
  linear_combination -(c * (D.tau v * D.sign v) + L.psi (D.form v v)) * two

end Link

end Gruppen2048.Chain
