module

public import Gruppen2048.ChainOrigin
public import Gruppen2048.CubicDual

/-! # Aus gleichen Marken und gleichem Ursprung wird ein Link -/

@[expose] public section

namespace Gruppen2048.Chain

open Gruppen2048.Binary (Vec)

variable {d k : ℕ}

theorem two_eq : (2 : F2) = 0 := by decide

/-- modulo vier ist 2·up additiv -/
theorem up_mod (a : F2) (z : ℤ) (hz : ((z : ℤ) : F2) = a) : (4:ℤ) ∣ 2 * up a - 2 * z := by
  have h3 := (cast_dvd (up a - z)).mp (by rw [Int.cast_sub,up_cast,hz,sub_self])
  obtain ⟨q,hq⟩ := h3
  exact ⟨q,by linear_combination 2 * hq⟩

theorem eps_cast (D : Datum (Vec d) (Vec k)) (u : Vec d) : ((D.eps u : ℤ) : F2) = 1 := by
  unfold Datum.eps; generalize D.sign u = c; revert c; decide

/-- Ein skalarer Kozykel mit verschwindender Diagonale ist ein Korand. -/
theorem scalar_split (c : Vec d → Vec d → F2) (hl : ∀ v, c 0 v = 0) (hr : ∀ v, c v 0 = 0)
    (ha : ∀ u v w, c u v + c (u+v) w = c v w + c u (v+w)) (hd : ∀ v, c v v = 0) :
    ∃ r : Vec d → F2, r 0 = 0 ∧ ∀ u v, c u v = r u + r v + r (u+v) := by
  obtain ⟨r,r0,hr⟩ := Binary.Third.split_diagonal (fun u v => (fun _ => c u v : Vec 1))
    (fun v => funext fun _ => hl v) (fun v => funext fun _ => hr v)
    (fun u v w => funext fun _ => ha u v w) (fun v => funext fun _ => hd v)
  refine ⟨fun v => r v 0,congrFun r0 0,fun u v => ?_⟩
  have h1 : c u v + r (u+v) 0 = r u 0 + r v 0 := congrFun (hr u v) 0
  rw [← h1,add_assoc,CharTwo.add_self_eq_zero,add_zero]

/-- Die Diagonale eines skalaren Kozykels ist die einer Bilinearform. -/
theorem scalar_bilinear (c : Vec d → Vec d → F2) (hl : ∀ v, c 0 v = 0) (hr : ∀ v, c v 0 = 0)
    (ha : ∀ u v w, c u v + c (u+v) w = c v w + c u (v+w)) :
    ∃ B : Vec d →+ Vec d →+ F2, ∀ v, c v v = B v v := by
  obtain ⟨B,l,l0,h⟩ := bilinear_split (fun u v => (fun _ => c u v : Vec 1))
    (fun v => funext fun _ => hl v) (fun v => funext fun _ => hr v)
    (fun u v w => funext fun _ => ha u v w)
  refine ⟨AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (fun v => B u v 0)
    (fun v w => by rw [map_add]; rfl)) (fun u v => AddMonoidHom.ext fun w => by
      change B (u+v) w 0 = B u w 0 + B v w 0
      rw [map_add]; rfl),fun v => ?_⟩
  have h1 := congrFun (h v v) 0
  rw [vec_twice,l0,add_zero,add_assoc,vec_twice,add_zero] at h1
  exact h1

namespace Datum

/-- Eine quadratische Funktion, die auf R verschwindet, ist v ↦ act v (S v). -/
theorem vanish_act (D : Datum (Vec d) (Vec k)) (B : Vec d →+ Vec d →+ F2) (h : ∀ v ∈ D.still, B v v = 0) :
    ∃ S : Vec d →+ Vec k, ∀ v, B v v = D.act v (S v) := by
  let a : Vec d →ₗ[F2] Module.Dual F2 (Vec k) :=
    (AddMonoidHom.mk' (fun v => (D.act v).toZModLinearMap 2) (fun u v => by
      refine LinearMap.ext fun w => ?_
      change D.act (u+v) w = D.act u w + D.act v w
      rw [map_add]; rfl)).toZModLinearMap 2
  obtain ⟨j,hj⟩ := Binary.Third.dual_pseudoinverse a
  let n : Vec d →ₗ[F2] Vec d := j.comp a
  have hn : ∀ v, v + n v ∈ D.still := by
    intro v w
    have h1 : a (n v) = a v := hj v
    have h2 : D.act (n v) w = D.act v w := LinearMap.congr_fun h1 w
    rw [map_add,AddMonoidHom.add_apply,h2,CharTwo.add_self_eq_zero]
  let S : Vec d →+ Vec k := AddMonoidHom.mk' (fun v i =>
      B (v + n v) (j (LinearMap.proj i)) + B (j (LinearMap.proj i)) v) (fun u v => by
    funext i
    change B (u+v+n (u+v)) _ + B _ (u+v) = (B (u+n u) _ + B _ u) + (B (v + n v) _ + B _ v)
    simp only [map_add,AddMonoidHom.add_apply]; ring)
  refine ⟨S,fun v => ?_⟩
  have h1 : ∀ l : Module.Dual F2 (Vec k), l (S v) = B (v + n v) (j l) + B (j l) v := by
    intro l
    have hl : l = ∑ i, l (Pi.single i 1) • (LinearMap.proj i : Module.Dual F2 (Vec k)) := by
      refine LinearMap.ext fun w => ?_
      conv_lhs => rw [show w = ∑ i, w i • (Pi.single i 1 : Vec k) by
        funext i; simp [Finset.sum_apply,Pi.single_apply]]
      simp [LinearMap.sum_apply,mul_comm]
    let f : Module.Dual F2 (Vec k) →ₗ[F2] F2 := (AddMonoidHom.mk' (fun l => l (S v)) (fun a b => rfl)).toZModLinearMap 2
    let g : Module.Dual F2 (Vec k) →ₗ[F2] F2 := (AddMonoidHom.mk' (fun l => B (v + n v) (j l) + B (j l) v)
      (fun a b => by simp only [map_add,AddMonoidHom.add_apply]; ring)).toZModLinearMap 2
    change f l = g l
    rw [hl,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul]; rfl
  have h2 : D.act v (S v) = B (v + n v) (n v) + B (n v) v := h1 (a v)
  have h3 := h _ (hn v)
  rw [h2]
  simp only [map_add,AddMonoidHom.add_apply] at h3 ⊢
  linear_combination h3 - (B v (n v) + B (n v) v + B (n v) (n v)) * two_eq

variable {D : Datum (Vec d) (Vec k)}

/-- Zwei abgeschlossene Daten, die sich nur in `top` unterscheiden. -/
theorem same_link (hD : D.Closed) (T : Vec d → Vec d → F2) (hT : (D.retop T).Closed)
    (hs : D.Slack (fun v => T v v + D.top v v)) : Nonempty (Link 0 D (D.retop T)) := by
  obtain ⟨ψ,m,hm⟩ := hs
  let N : Vec d → Vec d → F2 := fun u v => ψ (D.form u v) + m u * m v + D.sign u * m v
  let c : Vec d → Vec d → F2 := fun u v => T u v + D.top u v + N u v
  have hNl : ∀ u v w, N (u+v) w = N u w + N v w := by
    intro u v w; simp only [N,map_add,AddMonoidHom.add_apply]; ring
  have hNr : ∀ u v w, N u (v+w) = N u v + N u w := by
    intro u v w; simp only [N,map_add]; ring
  have cl : ∀ v, c 0 v = 0 := fun v => by
    have h1 := hT.left v; have h2 := hD.left v
    change T 0 v = 0 at h1
    simp only [c,N,h1,h2,map_zero,AddMonoidHom.zero_apply]; ring
  have cr : ∀ v, c v 0 = 0 := fun v => by
    have h1 := hT.right v; have h2 := hD.right v
    change T v 0 = 0 at h1
    simp only [c,N,h1,h2,map_zero]; ring
  have cc : ∀ u v w, c u v + c (u+v) w = c v w + c u (v+w) := by
    intro u v w
    have h1 := hD.cocycle u v w
    have h2 := hT.cocycle u v w
    simp only [retop] at h2
    simp only [c,hNl,hNr]
    linear_combination h2 - h1 + (- T v w - T u (v+w) + D.top u v + D.top (u+v) w) * two_eq
  obtain ⟨B,hB⟩ := scalar_bilinear c cl cr cc
  have sqr : ∀ y : F2, y * y = y := by decide
  obtain ⟨S,hS⟩ := D.vanish_act B (fun v hv => by
    have h1 : T v v + D.top v v = _ := hm v hv
    rw [← hB]
    change T v v + D.top v v + (ψ (D.form v v) + m v * m v + D.sign v * m v) = 0
    rw [h1,sqr]
    linear_combination (ψ (D.form v v) + m v + D.sign v * m v) * two_eq)
  obtain ⟨r,r0,hr⟩ := scalar_split (fun u v => c u v + D.act u (S v))
    (fun v => by simp only [cl,map_zero,AddMonoidHom.zero_apply,add_zero])
    (fun v => by simp only [cr,map_zero,add_zero])
    (fun u v w => by
      have := cc u v w
      simp only [map_add,AddMonoidHom.add_apply]
      linear_combination this)
    (fun v => by
      change c v v + D.act v (S v) = 0
      rw [← hS,hB,CharTwo.add_self_eq_zero])
  exact ⟨{
    g := AddMonoidHom.id _
    g_injective := Function.injective_id
    phi := AddMonoidHom.id _
    phi_injective := Function.injective_id
    psi := ψ
    bend := 0
    power := 1
    power_odd := rfl
    whole := fun _ => 0
    half := 0
    quarter := fun v => up (m v) + 2 * up (r v)
    shift := fun v => S v
    sign := fun _ => rfl
    act := fun _ _ => rfl
    tau := fun v x => by
      change D.tau v * x + D.act v 0 = _
      rw [map_zero,add_zero]
    form := fun u v => by
      change S u + S v + D.form u v = 0 + D.form u v + S (u+v)
      rw [map_add]; abel
    exact := fun u v => by
      change 0 + D.eps u * 0 + D.carry u v = 1 * D.carry u v + 0
      ring
    close := fun u v => by
      change (4:ℤ) ∣ up 0 * up 0 - up (D.sign u) * up 0 + (up (m u) + 2 * up (r u))
        + D.eps u * (up (m v) + 2 * up (r v)) - (up (m (u+v)) + 2 * up (r (u+v)))
        + up (D.mid u v) - 1 * up (D.mid u v)
        + 2 * up (D.tau u * (((0:ℤ) : F2) + 0 * 0) + D.act u (S v) + T u v + D.top u v + ψ (D.form u v))
      have h1 : D.tau u * (((0:ℤ) : F2) + 0 * 0) + D.act u (S v) + T u v + D.top u v + ψ (D.form u v)
          = r u + r v + r (u+v) + (m u * m v + D.sign u * m v) := by
        rw [← hr]
        change _ = T u v + D.top u v + (ψ (D.form u v) + m u * m v + D.sign u * m v) + D.act u (S v) + _
        rw [Int.cast_zero]
        linear_combination -(m u * m v + D.sign u * m v) * two_eq
      rw [h1]
      have h2 := up_mod _ (-(up (r u) + D.eps u * up (r v) - up (r (u+v))) - (up (m u) * up (m v) - up (D.sign u) * up (m v)))
        (show _ = r u + r v + r (u+v) + (m u * m v + D.sign u * m v) by
          simp only [Int.cast_neg,Int.cast_sub,Int.cast_add,Int.cast_mul,up_cast,eps_cast,one_mul]
          linear_combination -(r u + r v + m u * m v) * two_eq)
      have h3 := Model.half_boundary (D := D) m u v
      have h0 : up 0 = 0 := rfl
      rw [h0]
      convert h2 using 1
      linear_combination h3 }⟩

end Datum

end Gruppen2048.Chain
