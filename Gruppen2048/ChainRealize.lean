module

public import Gruppen2048.ChainBuild

/-! # Links werden allein durch die linearen Marken und den Ursprung bestimmt -/

@[expose] public section

namespace Gruppen2048.Chain

open Gruppen2048.Binary (Vec)

variable {d k : ℕ}

/-- Der lineare Teil eines Wechsels zwischen zwei Daten. -/
structure Match (D D' : Datum (Vec d) (Vec k)) where
  g : Vec d ≃+ Vec d
  phi : Vec k ≃+ Vec k
  bend : F2 →+ Vec k
  flip : F2
  sign : ∀ v, D'.sign (g v) = D.sign v
  root : ∀ v, D'.root (g v) = D.root v + flip * D.sign v
  act : ∀ v w, D'.act (g v) (phi w) = D.act v w
  tau : ∀ v x, D'.tau (g v) * x + D'.act (g v) (bend x) = D.tau v * x
  form : ∀ v, D'.form (g v) (g v) = bend ((D.root v + D.sign v) * D.root v) + phi (D.form v v)

namespace Match

variable {D D' : Datum (Vec d) (Vec k)} (M : Match D D')

include M in
theorem square (v : Vec d) : (D'.root (M.g v) + D'.sign (M.g v)) * D'.root (M.g v)
    = (D.root v + D.sign v) * D.root v := by
  rw [M.root,M.sign]
  generalize D.root v = a; generalize D.sign v = b; generalize M.flip = c
  revert a b c; decide

theorem polar (x v : Vec d) : D'.form (M.g x) (M.g v) + D'.form (M.g v) (M.g x) =
    M.bend ((D.root x + D.sign x) * D.root v + (D.root v + D.sign v) * D.root x)
      + M.phi (D.form x v + D.form v x) := by
  have h1 := M.form (x+v)
  have h2 := M.form x
  have h3 := M.form v
  simp only [map_add,AddMonoidHom.add_apply] at h1
  have e : (D.root x + D.root v + (D.sign x + D.sign v)) * (D.root x + D.root v) =
      ((D.root x + D.sign x) * D.root x + (D.root v + D.sign v) * D.root v) +
      ((D.root x + D.sign x) * D.root v + (D.root v + D.sign v) * D.root x) := by ring
  rw [e,map_add,map_add] at h1
  generalize M.bend ((D.root x + D.sign x) * D.root v + (D.root v + D.sign v) * D.root x) = p at *
  have a1 : ∀ a b c e f g i j l m : Vec k, a + b + (c + e) = f + g + p + (i + j + (l + m)) →
      a = f + i → e = g + m → b + c = p + (j + l) := by
    intro a b c e f g i j l m h ha he
    subst ha; subst he
    have : (f + i + (g + m)) + (b + c) = (f + i + (g + m)) + (p + (j + l)) := by
      calc _ = f + i + b + (c + (g + m)) := by abel
        _ = _ := by rw [h]; abel
    exact add_left_cancel this
  rw [map_add]
  refine (a1 _ _ _ _ _ _ _ _ _ _ ?_ h2 h3)
  convert h1 using 1 <;> abel

/-- Der Unterschied der mittleren Formen ist m² + C m. -/
theorem middle (hD : D.Closed) (hD' : D'.Closed) :
    ∃ m : Vec d →+ F2, ∀ v, D'.mid (M.g v) (M.g v) + D.mid v v = m v + D.sign v * m v := by
  let f : Vec d → F2 := fun v => D'.mid (M.g v) (M.g v) + D.mid v v
  let P : Vec d → Vec d → F2 := fun x v => (D'.mid (M.g x) (M.g v) + D.mid x v) + (D'.mid (M.g v) (M.g x) + D.mid v x)
  have hf : ∀ x v, f (x+v) = f x + f v + P x v := by
    intro x v; simp only [f,P,map_add,AddMonoidHom.add_apply]; ring
  have hl : ∀ x v, D.sign x * f v + (1 + D.sign v) * P x v = 0 := by
    intro x v
    have h1 := hD.law x v
    have h2 := hD'.law (M.g x) (M.g v)
    have h3 := M.square v
    have h4 := M.tau x ((D.root v + D.sign v) * D.root v)
    have h5 := M.tau v ((D.root x + D.sign x) * D.root v + (D.root v + D.sign v) * D.root x)
    have h6 : (D'.root (M.g x) + D'.sign (M.g x)) * D'.root (M.g v) + (D'.root (M.g v) + D'.sign (M.g v)) * D'.root (M.g x)
        = (D.root x + D.sign x) * D.root v + (D.root v + D.sign v) * D.root x := by
      rw [M.root,M.sign,M.root,M.sign]
      generalize D.root v = a; generalize D.sign v = b; generalize M.flip = c
      generalize D.root x = a'; generalize D.sign x = b'
      revert a b c a' b'; decide
    rw [h3,h6,M.form,M.polar,map_add,map_add,M.act,M.act,M.sign,M.sign] at h2
    simp only [f,P]
    linear_combination h1 + h2 - h4 - h5 - (D.tau x * ((D.root v + D.sign v) * D.root v)
      + D.tau v * ((D.root x + D.sign x) * D.root v + (D.root v + D.sign v) * D.root x)
      + D.act x (D.form v v) + D.act v (D.form x v + D.form v x)) * two_eq
  by_cases hx : ∃ x, D.sign x = 1
  · obtain ⟨x,hx⟩ := hx
    refine ⟨D'.mid (M.g x) |>.comp M.g.toAddMonoidHom |> (· + D.mid x + (D'.mid.flip (M.g x)).comp M.g.toAddMonoidHom + D.mid.flip x),fun v => ?_⟩
    have h := hl x v
    rw [hx] at h
    change f v = (D'.mid (M.g x) (M.g v) + D.mid x v + D'.mid (M.g v) (M.g x) + D.mid v x)
      + D.sign v * (D'.mid (M.g x) (M.g v) + D.mid x v + D'.mid (M.g v) (M.g x) + D.mid v x)
    simp only [P] at h
    linear_combination h - ((D'.mid (M.g x) (M.g v) + D.mid x v + D'.mid (M.g v) (M.g x) + D.mid v x)
      + D.sign v * (D'.mid (M.g x) (M.g v) + D.mid x v + D'.mid (M.g v) (M.g x) + D.mid v x)) * two_eq
  · have h0 : ∀ v, D.sign v = 0 := fun v => (dich _).resolve_right fun h => hx ⟨v,h⟩
    refine ⟨AddMonoidHom.mk' f (fun x v => ?_),fun v => ?_⟩
    · have h := hl x v
      rw [h0,h0] at h
      rw [hf]
      linear_combination h
    · change f v = f v + D.sign v * f v
      rw [h0]; ring

theorem up_cross (D : Datum (Vec d) (Vec k)) (s : F2) (u v : Vec d) :
    up (s * D.sign u) + D.eps u * up (s * D.sign v) - up (s * D.sign (u+v)) = 0 := by
  rw [map_add]
  simp only [Datum.eps]
  generalize D.sign u = a; generalize D.sign v = b
  revert s a b; decide

/-- Zu passenden Marken gibt es eine oberste Schicht mit einem Link. -/
theorem lift (hD : D.Closed) (hD' : D'.Closed) :
    ∃ T, (D'.retop T).Closed ∧ ∃ L : Link 0 D (D'.retop T), ∀ v, L.g v = M.g v := by
  obtain ⟨m,hm⟩ := M.middle hD hD'
  let N : Vec d →+ Vec d →+ F2 := AddMonoidHom.mk' (fun u => (D'.mid (M.g u)).comp M.g.toAddMonoidHom) (by
    intro u v; refine AddMonoidHom.ext fun w => ?_
    change D'.mid (M.g (u+v)) (M.g w) = D'.mid (M.g u) (M.g w) + D'.mid (M.g v) (M.g w)
    rw [map_add,map_add]; rfl)
  have sqr : ∀ y : F2, y * y = y := by decide
  obtain ⟨r,r0,hr⟩ := scalar_boundary (N + D.mid + tens m m + tens D.sign m) (by
    intro v
    change D'.mid (M.g v) (M.g v) + D.mid v v + m v * m v + D.sign v * m v = 0
    rw [hm,sqr]
    linear_combination (m v + D.sign v * m v) * two_eq)
  let K : Vec d →+ Vec d →+ Vec k := AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (fun v =>
      D'.form (M.g u) (M.g v) + M.bend ((D.root u + D.sign u) * D.root v) + M.phi (D.form u v)) (by
        intro v w; simp only [map_add,mul_add]; abel)) (by
      intro u v; refine AddMonoidHom.ext fun w => ?_
      change D'.form (M.g (u+v)) (M.g w) + M.bend ((D.root (u+v) + D.sign (u+v)) * D.root w) + M.phi (D.form (u+v) w)
        = (D'.form (M.g u) (M.g w) + M.bend ((D.root u + D.sign u) * D.root w) + M.phi (D.form u w))
        + (D'.form (M.g v) (M.g w) + M.bend ((D.root v + D.sign v) * D.root w) + M.phi (D.form v w))
      have e : (D.root (u+v) + D.sign (u+v)) * D.root w = (D.root u + D.sign u) * D.root w + (D.root v + D.sign v) * D.root w := by
        rw [map_add,map_add]; ring
      rw [e]
      simp only [map_add,AddMonoidHom.add_apply]; abel)
  obtain ⟨S,S0,hS⟩ := boundary_of_diag K (by
    intro v
    change D'.form (M.g v) (M.g v) + M.bend _ + M.phi (D.form v v) = 0
    rw [M.form,add_assoc,vec_twice])
  let w : Vec d → ℤ := fun v => up (M.flip * D.sign v * D.root v)
  have w2 : ∀ v, 2 * w v = up (D.root v) - up (D'.root (M.g v)) + up (M.flip * D.sign v) := by
    intro v
    simp only [w,M.root]
    generalize D.root v = a; generalize D.sign v = b; generalize M.flip = c
    revert a b c; decide
  have w0 : w 0 = 0 := by simp only [w,map_zero,mul_zero,up_zero]
  let E : Vec d → Vec d → ℤ := fun u v => up (m u) * up (m v) - up (D.sign u) * up (m v)
    + up (r u) + D.eps u * up (r v) - up (r (u+v)) + up (D'.mid (M.g u) (M.g v)) - 1 * up (D.mid u v)
  have hE : ∀ u v, ∃ q, E u v = 2 * q := by
    intro u v
    have h1 : ((E u v : ℤ) : F2) = 0 := by
      have h2 : D'.mid (M.g u) (M.g v) + D.mid u v + m u * m v + D.sign u * m v = r u + r v + r (u+v) := hr u v
      simp only [E,Int.cast_sub,Int.cast_add,Int.cast_mul,up_cast,eps_cast,one_mul]
      linear_combination h2 + (r u + r v - D.mid u v - D.sign u * m v) * two_eq
    exact (cast_dvd _).mp h1
  choose q hq using hE
  have q0 : ∀ v, q 0 v = 0 := by
    intro v
    have h1 := hq 0 v
    simp only [E,map_zero,up_zero,r0,zero_mul,Datum.eps,AddMonoidHom.zero_apply,zero_add,mul_zero] at h1
    omega
  have q1 : ∀ v, q v 0 = 0 := by
    intro v
    have h1 := hq v 0
    simp only [E,map_zero,up_zero,r0,add_zero,mul_zero] at h1
    omega
  let X : Vec d → Vec d → F2 := fun u v => (q u v : F2) + D'.tau (M.g u) * (w v : F2) + D'.act (M.g u) (S v) + D.top u v
  let T : Vec d → Vec d → F2 := fun u v => X (M.g.symm u) (M.g.symm v)
  have hT : ∀ u v, T (M.g u) (M.g v) = X u v := by
    intro u v; simp only [T,AddEquiv.symm_apply_apply]
  let L : Link 0 D (D'.retop T) := {
    g := M.g.toAddMonoidHom
    g_injective := M.g.injective
    phi := M.phi.toAddMonoidHom
    phi_injective := M.phi.injective
    psi := 0
    bend := M.bend
    power := 1
    power_odd := rfl
    whole := w
    half := m
    quarter := fun v => up (r v)
    shift := S
    sign := M.sign
    act := M.act
    tau := M.tau
    form := fun u v => by
      have h : D'.form (M.g u) (M.g v) + M.bend ((D.root u + D.sign u) * D.root v) + M.phi (D.form u v)
        = S u + S v + S (u+v) := hS u v
      change S u + S v + D'.form (M.g u) (M.g v) = M.bend ((D.root u + D.sign u) * D.root v) + M.phi (D.form u v) + S (u+v)
      have mv : ∀ a b c e f : Vec k, a + b + c = e + f → e + a = b + c + f := by
        intro a b c e f h
        calc e + a = e + a + ((b + c) + (b+c)) + (f+f) := by rw [vec_twice,vec_twice]; abel
          _ = (a + b + c) + (e + f) + (b + c + f) := by abel
          _ = _ := by rw [h,vec_twice,zero_add]
      exact mv _ _ _ _ _ h
    exact := fun u v => by
      change w u + D.eps u * w v + D'.carry (M.g u) (M.g v) = 1 * D.carry u v + w (u+v)
      have h1 := D.two_carry u v
      have h2 := D'.two_carry (M.g u) (M.g v)
      have h3 : D'.eps (M.g u) = D.eps u := by simp only [Datum.eps,M.sign]
      rw [h3,← map_add] at h2
      have h4 := up_cross D M.flip u v
      have h5 : 2 * (w u + D.eps u * w v + D'.carry (M.g u) (M.g v)) = 2 * (1 * D.carry u v + w (u+v)) := by
        linear_combination w2 u + D.eps u * w2 v - w2 (u+v) + h2 - h1 + h4
      linarith
    close := fun u v => by
      change (4:ℤ) ∣ E u v + 2 * up (D'.tau (M.g u) * ((w v : F2) + 0 * m v) + D'.act (M.g u) (S v) + T (M.g u) (M.g v)
        + D.top u v + 0)
      have h1 : D'.tau (M.g u) * ((w v : F2) + 0 * m v) + D'.act (M.g u) (S v) + T (M.g u) (M.g v) + D.top u v + 0
          = (q u v : F2) := by
        rw [hT]
        simp only [X]
        linear_combination (D.top u v + D'.act (M.g u) (S v) + D'.tau (M.g u) * (w v : F2)) * two_eq
      rw [h1,hq]
      obtain ⟨c,hc⟩ := (cast_dvd (q u v + up (q u v : F2))).mp (by
        rw [Int.cast_add,up_cast,CharTwo.add_self_eq_zero])
      exact ⟨c,by linear_combination 2 * hc⟩ }
  refine ⟨T,L.closed hD (fun v => ?_) (fun v => ?_),L,fun _ => rfl⟩
  · change X (M.g.symm 0) (M.g.symm v) = 0
    simp only [X,map_zero,q0,hD.left,zero_mul,AddMonoidHom.zero_apply,Int.cast_zero,add_zero]
  · change X (M.g.symm v) (M.g.symm 0) = 0
    simp only [X,map_zero,q1,hD.right,w0,S0,mul_zero,Int.cast_zero,add_zero]

/-- Verschiebungen werden von den Marken mitgeführt. -/
theorem slack {f : Vec d → F2} (hf : D'.Slack f) : D.Slack (fun v => f (M.g v)) := by
  obtain ⟨ψ,m,h⟩ := hf
  have hs : ∀ v ∈ D.still, M.g v ∈ D'.still := by
    intro v hv w
    obtain ⟨y,rfl⟩ := M.phi.surjective w
    rw [M.act]; exact hv y
  refine ⟨ψ.comp M.phi.toAddMonoidHom,m.comp M.g.toAddMonoidHom + (AddMonoidHom.mulLeft (ψ (M.bend 1))).comp D.root,fun v hv => ?_⟩
  have h1 := h _ (hs v hv)
  rw [M.form,M.sign,map_add] at h1
  have h2 : ∀ x : F2, ψ (M.bend x) = ψ (M.bend 1) * x := by
    intro x
    rcases dich x with a | a
    · rw [a,map_zero,map_zero,mul_zero]
    · rw [a,mul_one]
  have sqr : ∀ y : F2, y * y = y := by decide
  change f (M.g v) = ψ (M.phi (D.form v v)) + (m (M.g v) + ψ (M.bend 1) * D.root v)
    + D.sign v * (m (M.g v) + ψ (M.bend 1) * D.root v)
  rw [h1,h2]
  linear_combination ψ (M.bend 1) * sqr (D.root v)

/-- Rückrichtung. -/
def symm : Match D' D where
  g := M.g.symm
  phi := M.phi.symm
  bend := M.phi.symm.toAddMonoidHom.comp M.bend
  flip := M.flip
  sign v := by
    have := M.sign (M.g.symm v); rwa [AddEquiv.apply_symm_apply,eq_comm] at this
  root v := by
    have h1 := M.root (M.g.symm v); have h2 := M.sign (M.g.symm v)
    rw [AddEquiv.apply_symm_apply] at h1 h2
    rw [h1,h2]; linear_combination -(M.flip * D.sign (M.g.symm v)) * two_eq
  act v w := by
    have := M.act (M.g.symm v) (M.phi.symm w)
    rwa [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,eq_comm] at this
  tau v x := by
    have h1 := M.tau (M.g.symm v) x
    have h2 := M.act (M.g.symm v) (M.phi.symm (M.bend x))
    rw [AddEquiv.apply_symm_apply] at h1 h2
    rw [AddEquiv.apply_symm_apply] at h2
    change D.tau (M.g.symm v) * x + D.act (M.g.symm v) (M.phi.symm (M.bend x)) = _
    rw [← h2]
    linear_combination -h1 + (D'.act v (M.bend x)) * two_eq
  form v := by
    have h1 := M.form (M.g.symm v)
    have h2 := M.square (M.g.symm v)
    rw [AddEquiv.apply_symm_apply] at h1 h2
    change _ = M.phi.symm (M.bend _) + M.phi.symm (D'.form v v)
    rw [h2,h1,map_add,AddEquiv.symm_apply_apply,← add_assoc,vec_twice,zero_add]

/-- Gleiche Marken und gleicher Ursprung ergeben einen Link. -/
theorem link (hD : D.Closed) (hP : D.Proper) (hD' : D'.Closed) (hf : D.Flat) (hf' : D'.Flat)
    (hs : D.Slack (fun v => D'.top (M.g v) (M.g v) + D.top v v)) : Nonempty (Link 0 D D') := by
  obtain ⟨T,hT,L,hL⟩ := M.lift hD hD'
  have h1 := L.origin hD hP hT hf ⟨hf'.flat⟩
  have h2 : D.Slack (fun v => D'.top (M.g v) (M.g v) + T (M.g v) (M.g v)) := by
    refine (h1.add hs).congr fun v _ => ?_
    change _ = T (L.g v) (L.g v) + D.top v v + (D'.top (M.g v) (M.g v) + D.top v v)
    rw [hL]; linear_combination -(D.top v v) * two_eq
  have h3 : (D'.retop T).Slack (fun v => D'.top v v + T v v) := by
    have h4 := M.symm.slack h2
    obtain ⟨a,m,h5⟩ := h4
    refine ⟨a,m,fun v hv => ?_⟩
    have h6 : D'.top (M.g (M.g.symm v)) (M.g (M.g.symm v)) + T (M.g (M.g.symm v)) (M.g (M.g.symm v)) = _ := h5 v hv
    rw [AddEquiv.apply_symm_apply] at h6
    exact h6
  have L2 : Nonempty (Link 0 (D'.retop T) D') := Datum.same_link hT D'.top hD' h3
  obtain ⟨F,hF⟩ := (iso_iff_link hD hT vec_twice vec_twice 1).mpr ⟨L⟩
  obtain ⟨F',hF'⟩ := (iso_iff_link hT hD' vec_twice vec_twice 1).mpr L2
  exact (iso_iff_link hD hD' vec_twice vec_twice 1).mp ⟨F.trans F',fun x => (hF' _).trans (hF x)⟩

end Match

end Gruppen2048.Chain
