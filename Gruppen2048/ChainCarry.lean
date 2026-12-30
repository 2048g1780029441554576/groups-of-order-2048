module

public import Gruppen2048.ChainMark
public import Gruppen2048.ChainTypes

/-! # Marken und Ursprung eines Datums -/

@[expose] public section

namespace Gruppen2048.Chain

open Gruppen2048.Binary (Vec F Pair diag bil columns pol)
open Gruppen2048.Binary.Third (Covec Coeffs First toField fromField changeCoeffs)

variable {d k : ℕ}

/-- D hat die Marken M und auf R den Ursprung c. -/
structure Carries (D : Datum (Vec d) (Vec k)) (M : Mark d k) (c : Coeffs d) : Prop where
  sign : ∀ v, D.sign v = M.C v
  root : ∀ v, D.root v = M.b v
  tau : ∀ v, D.tau v = M.tau v
  act : ∀ v w, D.act v w = M.mu v w
  form : ∀ v, D.form v v = M.q v
  top : ∀ v ∈ D.still, D.top v v = toField (diag c v)

/-- Koeffizienten zu einer Bilinearform. -/
theorem exists_coeffs (B : Vec d →+ Vec d →+ F2) : ∃ c : Coeffs d, ∀ v, toField (diag c v) = B v v := by
  refine ⟨columns (fun v => fromField (B v v)),fun v => ?_⟩
  rw [Binary.reconstruct _ (by rw [map_zero,map_zero]) (by
    intro x y z
    simp only [pol,← map_sub,← map_add]
    congr 1
    simp only [map_add,AddMonoidHom.add_apply]; ring)]
  rfl

theorem exists_formula (D : Datum (Vec d) (Vec k)) : ∃ a : Pair d → Vec k, diag a = fun v => D.form v v :=
  ⟨columns (fun v => D.form v v),Binary.reconstruct _ (by rw [map_zero]) (by
    intro x y z
    simp only [pol,map_add,AddMonoidHom.add_apply]; abel)⟩

/-- Die Diagonale von top ist auf R eine quadratische Form. -/
theorem natural {D : Datum (Vec d) (Vec k)} (hD : D.Closed) (hf : D.Flat) :
    ∃ c : Coeffs d, ∀ v ∈ D.still, D.top v v = toField (diag c v) := by
  obtain ⟨p,hp,hp'⟩ := exists_projection D.still
  obtain ⟨B,hB⟩ := scalar_bilinear (fun u v => D.top (p u) (p v)) (fun v => by rw [map_zero]; exact hD.left _)
    (fun v => by rw [map_zero]; exact hD.right _) (fun u v w => by
      have h := hD.cocycle (p u) (p v) (p w)
      have h1 : D.act (p u) (D.form (p v) (p w)) = 0 := hp u _
      rw [hf.flat _ (hp v) _ (hp w),hf.flat _ (hp u) _ (hp w),hf.flat _ (hp u) _ (hp v),
        Datum.still_product hD hf (hp u) (hp v) (hp w),h1] at h
      simp only [map_add]
      linear_combination h - (D.top (p v) (p w) + D.top (p u) (p v + p w)) * two_eq)
  obtain ⟨c,hc⟩ := exists_coeffs B
  exact ⟨c,fun v hv => by rw [hc,← hB,hp' v hv]⟩

/-- Lineare Fassungen der additiven Abbildungen. -/
def markOf (D : Datum (Vec d) (Vec k)) : Mark d k where
  C := D.sign.toZModLinearMap 2
  b := D.root.toZModLinearMap 2
  tau := D.tau.toZModLinearMap 2
  mu := (AddMonoidHom.mk' (fun v => (D.act v).toZModLinearMap 2) (fun u v => by
    refine LinearMap.ext fun w => ?_
    change D.act (u+v) w = D.act u w + D.act v w
    rw [map_add]; rfl)).toZModLinearMap 2
  q := fun v => D.form v v

theorem free_of_proper {D : Datum (Vec d) (Vec k)} (hP : D.Proper) (a : F) (U : Vec k →ₗ[F] F)
    (h : ∀ v, a * ((D.root v + D.sign v) * D.root v) + U (D.form v v) = 0) : a = 0 ∧ U = 0 := by
  let f : F2 × Vec k →+ F2 := AddMonoidHom.mk' (fun x => a * x.1 + U x.2) (fun x y => by
    change a * (x.1+y.1) + U (x.2+y.2) = _
    rw [map_add]; ring)
  have h1 : AddSubgroup.closure (Set.range D.diag) ≤ f.ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨v,rfl⟩
    exact h v
  rw [show AddSubgroup.closure (Set.range D.diag) = ⊤ from hP] at h1
  have h2 : ∀ x, f x = 0 := fun x => h1 (AddSubgroup.mem_top x)
  refine ⟨?_,LinearMap.ext fun w => ?_⟩
  · have : a * 1 + U 0 = 0 := h2 (1,0)
    rwa [map_zero,add_zero,mul_one] at this
  · have : a * 0 + U w = 0 := h2 (0,w)
    rwa [mul_zero,zero_add] at this

theorem proper_of_free {D : Datum (Vec d) (Vec k)} (h : ∀ (a : F) (U : Vec k →ₗ[F] F),
    (∀ v, a * ((D.root v + D.sign v) * D.root v) + U (D.form v v) = 0) → a = 0 ∧ U = 0) : D.Proper := by
  let S : Submodule F2 (F2 × Vec k) := Submodule.span F2 (Set.range D.diag)
  have hS : S = ⊤ := by
    by_contra hne
    obtain ⟨f,hf',hf⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.mpr hne)
    obtain ⟨h1,h2⟩ := h (f (1,0)) (f.comp (LinearMap.inr F2 F2 (Vec k))) (fun v => by
      have h3 : f (D.diag v) = 0 := hf (Submodule.subset_span ⟨v,rfl⟩)
      have h4 : D.diag v = ((D.root v + D.sign v) * D.root v) • ((1,0) : F2 × Vec k) + (0,D.form v v) := by
        refine Prod.ext ?_ ?_
        · change (D.root v + D.sign v) * D.root v = _ * 1 + 0
          rw [mul_one,add_zero]
        · change D.form v v = _ • (0 : Vec k) + D.form v v
          rw [smul_zero,zero_add]
      rw [h4,map_add,map_smul,smul_eq_mul] at h3
      change f (1,0) * _ + f (0,D.form v v) = 0
      rw [mul_comm]; exact h3)
    apply hf'
    refine LinearMap.ext fun x => ?_
    have h5 : x = x.1 • ((1,0) : F2 × Vec k) + (0,x.2) := Prod.ext (by
      change x.1 = x.1 * 1 + 0; rw [mul_one,add_zero]) (by
      change x.2 = x.1 • (0 : Vec k) + x.2; rw [smul_zero,zero_add])
    have h6 : f (0,x.2) = 0 := LinearMap.congr_fun h2 x.2
    rw [h5,map_add,map_smul,h1,h6]; simp
  change AddSubgroup.closure _ = ⊤
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ S := hS ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => x ∈ AddSubgroup.closure (Set.range D.diag)) ?_ ?_ ?_ ?_ hx
  · exact fun x hx => AddSubgroup.subset_closure hx
  · exact zero_mem _
  · exact fun x y _ _ hx hy => add_mem hx hy
  · intro a x _ hx
    rcases dich a with e | e
    · rw [e,zero_smul]; exact zero_mem _
    · rw [e,one_smul]; exact hx

namespace Carries

variable {D D' : Datum (Vec d) (Vec k)} {M M' : Mark d k} {c c' : Coeffs d}

theorem still_iff (h : Carries D M c) (v : Vec d) : v ∈ D.still ↔ v ∈ M.still :=
  ⟨fun a => LinearMap.ext fun w => (h.act v w).symm.trans (a w),fun a w => by
    rw [h.act,show M.mu v = 0 from a]; rfl⟩

theorem q_value (h : Carries D M c) (v : Vec d) : (D.root v + D.sign v) * D.root v = M.Q v := by
  rw [h.root,h.sign]; rfl

theorem polar (h : Carries D M c) (x v : Vec d) : pol M.q x v = D.form x v + D.form v x := by
  simp only [pol,← h.form,map_add,AddMonoidHom.add_apply]; abel

theorem slack_iff (h : Carries D M c) (e : Coeffs d) : D.Slack (fun v => toField (diag e v)) ↔ e ∈ M.slack := by
  constructor
  · rintro ⟨U,m,hm⟩
    refine ⟨U.toZModLinearMap 2,m.toZModLinearMap 2,fun v hv => ?_⟩
    have := hm v ((h.still_iff v).mpr hv)
    rw [h.form,h.sign] at this; exact this
  · rintro ⟨U,m,hm⟩
    refine ⟨U.toAddMonoidHom,m.toAddMonoidHom,fun v hv => ?_⟩
    have := hm v ((h.still_iff v).mp hv)
    rw [← h.form,← h.sign] at this; exact this

theorem good (h : Carries D M c) (hD : D.Closed) (hP : D.Proper) : M.Good := by
  refine ⟨?_,?_,fun a U hU => free_of_proper hP a U (fun v => by rw [h.q_value,h.form]; exact hU v)⟩
  · obtain ⟨a,ha⟩ := exists_formula D
    exact ⟨a,ha.trans (funext h.form)⟩
  · obtain ⟨o,ho⟩ := exists_coeffs D.mid
    refine ⟨o,fun x v => ?_⟩
    have e : toField (pol (diag o) x v) = D.mid x v + D.mid v x := by
      simp only [pol,map_sub,ho,map_add,AddMonoidHom.add_apply]; ring
    have h1 := hD.law x v
    rw [e,ho,h.polar,← h.sign,← h.sign,← h.tau,← h.tau,← h.act,← h.act,← h.form,← h.q_value]
    have e2 : M.Qpol x v = (D.root x + D.sign x) * D.root v + (D.root v + D.sign v) * D.root x := by
      simp only [Mark.Qpol,h.root,h.sign]
    rw [e2]; linear_combination h1

end Carries

/-- Jedes flache Datum trägt Marken und einen Ursprung. -/
theorem carries_of {D : Datum (Vec d) (Vec k)} (hD : D.Closed) (hf : D.Flat) : ∃ c, Carries D (markOf D) c := by
  obtain ⟨c,hc⟩ := natural hD hf
  exact ⟨c,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl,hc⟩

/-- Addition einer Bilinearform zur obersten Schicht. -/
theorem Datum.Closed.shift {D : Datum (Vec d) (Vec k)} (hD : D.Closed) (B : Vec d →+ Vec d →+ F2) :
    (D.retop (fun u v => D.top u v + B u v)).Closed := by
  refine ⟨fun v => ?_,fun v => ?_,fun u v w => ?_⟩
  · change D.top 0 v + B 0 v = 0
    rw [hD.left,map_zero]; rfl
  · change D.top v 0 + B v 0 = 0
    rw [hD.right,map_zero]; rfl
  · have h := hD.cocycle u v w
    change D.top u v + B u v + (D.top (u+v) w + B (u+v) w) + (D.top v w + B v w) + (D.top u (v+w) + B u (v+w)) = _
    rw [map_add,map_add]
    change _ = D.sign u * D.mid v w + D.mid u w * D.mid v w + D.mid u v * D.mid u w
      + D.tau u * ((D.root v + D.sign v) * D.root w) + D.act u (D.form v w)
    rw [← h]
    simp only [AddMonoidHom.add_apply]
    linear_combination (B u v + B u w + B v w) * two_eq

def bilHom {n : ℕ} (a : Pair d → Vec n) : Vec d →+ Vec d →+ Vec n :=
  AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (fun v => bil a u v) (fun v w => by
    simp only [bil,Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib])) (by
    intro u v; refine AddMonoidHom.ext fun w => ?_
    change bil a (u+v) w = bil a u w + bil a v w
    simp only [bil,Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib])

def scalarHom (o : Coeffs d) : Vec d →+ Vec d →+ F2 :=
  AddMonoidHom.mk' (fun u => (toField.toAddMonoidHom).comp (bilHom o u)) (by
    intro u v; refine AddMonoidHom.ext fun w => ?_
    change toField (bilHom o (u+v) w) = toField (bilHom o u w) + toField (bilHom o v w)
    rw [map_add,AddMonoidHom.add_apply,map_add])

theorem scalar_diag (o : Coeffs d) (v : Vec d) : scalarHom o v v = toField (diag o v) := rfl

/-- Zu guten Marken und jedem Ursprung gibt es ein flaches Datum. -/
theorem exists_carrier {M : Mark d k} (hM : M.Good) (c : Coeffs d) :
    ∃ D : Datum (Vec d) (Vec k), D.Closed ∧ D.Proper ∧ D.Flat ∧ Carries D M c := by
  obtain ⟨⟨a,ha⟩,⟨o,ho⟩,hf⟩ := hM
  let D0 : Datum (Vec d) (Vec k) := {
    sign := M.C.toAddMonoidHom
    root := M.b.toAddMonoidHom
    tau := M.tau.toAddMonoidHom
    mid := scalarHom o
    act := AddMonoidHom.mk' (fun v => (M.mu v).toAddMonoidHom) (fun u v => AddMonoidHom.ext fun w => by
      change M.mu (u+v) w = M.mu u w + M.mu v w
      rw [map_add]; rfl)
    form := bilHom a
    top := fun _ _ => 0 }
  have hform : ∀ v, bilHom a v v = M.q v := fun v => by rw [← ha]; rfl
  obtain ⟨T0,h0⟩ := exists_top D0 (by
    intro x v
    have h := ho x v
    have e : pol M.q x v = bilHom a x v + bilHom a v x := by
      rw [← ha,Binary.pol_diag]; rfl
    have e1 : toField (pol (diag o) x v) = scalarHom o x v + scalarHom o v x := by
      rw [Binary.pol_diag,map_add]; rfl
    rw [e,e1] at h
    change M.C x * scalarHom o v v + (1 + M.C v) * (scalarHom o x v + scalarHom o v x) + M.tau x * M.Q v
      + M.tau v * M.Qpol x v + M.mu x (bilHom a v v) + M.mu v (bilHom a x v + bilHom a v x) = 0
    rw [hform]; exact h)
  obtain ⟨N,T,h1,h2,_⟩ := flatten h0
  obtain ⟨c0,hc0⟩ := natural h1 h2
  refine ⟨_,h1.shift (scalarHom (c0 + c)),proper_of_free fun a U h => hf a U fun v => ?_,⟨h2.flat⟩,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,hform,fun v hv => ?_⟩
  · have := h v
    change a * M.Q v + U (bilHom _ v v) = 0 at this
    rwa [hform] at this
  · have h3 := hc0 v hv
    change T v v + scalarHom (c0+c) v v = _
    change T v v = _ at h3
    rw [scalar_diag,Binary.Third.diag_add,map_add,h3]
    linear_combination toField (diag c0 v) * two_eq

end Gruppen2048.Chain
