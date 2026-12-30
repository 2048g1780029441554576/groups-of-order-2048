module

public import Gruppen2048.ChainBridge

/-! # Flache Daten

Auf R = ker act lässt sich `mid` durch einen Wechsel zu null machen. Danach ist
`top` auf R ein Kozykel, denn der verbleibende Term τ(u)(b+C)(v)b(w) verschwindet
dort. Die Diagonale von `top` auf R ist der natürliche Ursprung der Faser.
-/

@[expose] public section

namespace Gruppen2048.Chain

open Gruppen2048.Binary (Vec)

variable {d k : ℕ}

/-- Eine bilineare Abbildung mit verschwindender Diagonale ist ein Korand. -/
theorem boundary_of_diag {n : ℕ} (B : Vec d →+ Vec d →+ Vec n) (h : ∀ v, B v v = 0) :
    ∃ r : Vec d → Vec n, r 0 = 0 ∧ ∀ u v, B u v = r u + r v + r (u+v) := by
  obtain ⟨r,r0,hr⟩ := Binary.Third.split_diagonal (fun u v => B u v)
    (fun v => by simp) (fun v => by simp)
    (fun u v w => by simp only [map_add,AddMonoidHom.add_apply]; abel) h
  refine ⟨r,r0,fun u v => ?_⟩
  have h1 : B u v + r (u+v) = r u + r v := hr u v
  rw [← h1,add_assoc,vec_twice,add_zero]

/-- Skalare Fassung. -/
theorem scalar_boundary (B : Vec d →+ Vec d →+ F2) (h : ∀ v, B v v = 0) :
    ∃ r : Vec d → F2, r 0 = 0 ∧ ∀ u v, B u v = r u + r v + r (u+v) := by
  let c : F2 →+ Vec 1 := AddMonoidHom.mk' (fun x _ => x) (fun _ _ => rfl)
  let B' : Vec d →+ Vec d →+ Vec 1 := AddMonoidHom.mk' (fun u => c.comp (B u)) (by
    intro u v; refine AddMonoidHom.ext fun w => ?_
    change c (B (u+v) w) = c (B u w) + c (B v w)
    rw [map_add,AddMonoidHom.add_apply,map_add])
  obtain ⟨r,r0,hr⟩ := boundary_of_diag B' (fun v => by
    change c (B v v) = 0; rw [h,map_zero])
  exact ⟨fun v => r v 0,congrFun r0 0,fun u v => congrFun (hr u v) 0⟩

/-- Produkt zweier Linearformen als Bilinearform. -/
def tens (a b : Vec d →+ F2) : Vec d →+ Vec d →+ F2 :=
  AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (fun v => a u * b v) (fun v w => by rw [map_add,mul_add])) (by
    intro u v; refine AddMonoidHom.ext fun w => ?_
    change a (u+v) * b w = a u * b w + a v * b w
    rw [map_add,add_mul])

@[simp] theorem tens_apply (a b : Vec d →+ F2) (u v : Vec d) : tens a b u v = a u * b v := rfl

namespace Datum

variable (D : Datum (Vec d) (Vec k))

/-- Der gemeinsame Kern der Wirkung. -/
def still : Submodule F2 (Vec d) where
  carrier := {v | ∀ w, D.act v w = 0}
  zero_mem' := fun w => by rw [map_zero]; rfl
  add_mem' := fun {u v} hu hv w => by rw [map_add,AddMonoidHom.add_apply,hu,hv,add_zero]
  smul_mem' := fun a v hv w => by
    rcases dich a with h | h
    · rw [h,zero_smul,map_zero]; rfl
    · rw [h,one_smul]; exact hv w

theorem mem_still {v : Vec d} : v ∈ D.still ↔ ∀ w, D.act v w = 0 := Iff.rfl

/-- Die lineare Fassung der Symmetrisierung. -/
theorem Closed.law {D : Datum (Vec d) (Vec k)} (hD : D.Closed) (x v : Vec d) :
    D.sign x * D.mid v v + (D.mid x v + D.mid v x) + D.sign v * (D.mid x v + D.mid v x)
      + D.tau x * ((D.root v + D.sign v) * D.root v)
      + D.tau v * ((D.root x + D.sign x) * D.root v + (D.root v + D.sign v) * D.root x)
      + D.act x (D.form v v) + D.act v (D.form x v + D.form v x) = 0 := by
  have h := hD.sum x v
  rw [map_add]
  simp only at h
  have sqr : ∀ y : F2, y * y = y := by decide
  have two : (2 : F2) = 0 := by decide
  linear_combination h - sqr (D.mid x v) - sqr (D.mid v x)
    - (D.mid x v * D.mid v v + D.mid v x * D.mid v v) * two

/-- Auf R ist die Diagonale von `mid` von der Form m + C m. -/
theorem still_mid {D : Datum (Vec d) (Vec k)} (hD : D.Closed) {v : Vec d} (hv : v ∈ D.still) :
    D.mid v v = D.line v + D.sign v * D.line v := by
  rcases dich (D.sign v) with h | h
  · rw [h,zero_mul,add_zero]; exact (line_extends hD v ⟨h,hv⟩).symm
  · have h1 := hD.law v v
    have h2 : D.act v (D.form v v + D.form v v) = 0 := hv _
    rw [h2,hv,h] at h1
    rw [h,one_mul,CharTwo.add_self_eq_zero]
    revert h1
    generalize D.mid v v = a; generalize D.tau v = t; generalize D.root v = r
    revert a t r; decide

structure Flat : Prop where
  flat : ∀ u ∈ D.still, ∀ v ∈ D.still, D.mid u v = 0

/-- Auf R verschwindet das Produkt τ ⊗ (b+C) ⊗ b. -/
theorem still_product {D : Datum (Vec d) (Vec k)} (hD : D.Closed) (hf : D.Flat)
    {u v w : Vec d} (hu : u ∈ D.still) (hv : v ∈ D.still) (hw : w ∈ D.still) :
    D.tau u * ((D.root v + D.sign v) * D.root w) = 0 := by
  by_contra hne
  have h0 : D.tau u = 1 ∧ D.root v + D.sign v = 1 ∧ D.root w = 1 := by
    revert hne
    generalize D.tau u = a; generalize D.root v + D.sign v = b; generalize D.root w = c
    revert a b c; decide
  have key : ∀ x ∈ D.still, ∀ y ∈ D.still, D.root y + D.sign y = 1 → D.root y = 1 →
      D.tau x = D.tau y * D.sign x := by
    intro x hx y hy h1 h2
    have h3 := hD.law x y
    have e1 : D.act y (D.form x y + D.form y x) = 0 := hy _
    rw [hf.flat x hx y hy,hf.flat y hy x hx,hf.flat y hy y hy,hx,e1,h1,h2] at h3
    revert h3
    generalize D.tau x = a; generalize D.tau y = b; generalize D.sign x = c; generalize D.root x = e
    generalize D.sign y = f
    revert a b c e f; decide
  obtain ⟨y,hy,h1,h2⟩ : ∃ y ∈ D.still, D.root y + D.sign y = 1 ∧ D.root y = 1 := by
    rcases dich (D.root v) with a | a
    · rcases dich (D.root w + D.sign w) with b | b
      · refine ⟨v+w,add_mem hv hw,?_,?_⟩
        · rw [map_add,map_add]
          calc _ = (D.root v + D.sign v) + (D.root w + D.sign w) := by ring
            _ = 1 := by rw [h0.2.1,b,add_zero]
        · rw [map_add,a,h0.2.2,zero_add]
      · exact ⟨w,hw,b,h0.2.2⟩
    · exact ⟨v,hv,h0.2.1,a⟩
  have h3 := key y hy y hy h1 h2
  have h4 := key u hu y hy h1 h2
  rw [h0.1] at h4
  revert h1 h2 h3 h4
  generalize D.root y = a; generalize D.sign y = b; generalize D.tau y = c; generalize D.sign u = e
  revert a b c e; decide

end Datum

/-- Abgeschlossenheit geht unter Links über, die auf V surjektiv sind. -/
theorem Link.closed {D D' : Datum (Vec d) (Vec k)} (hD : D.Closed) (L : Link 0 D D')
    (h1 : ∀ v, D'.top 0 v = 0) (h2 : ∀ v, D'.top v 0 = 0) : D'.Closed := by
  let F := L.equiv 1 rfl
  refine closed_of_assoc (h := 1) h1 h2 fun x y z => ?_
  obtain ⟨x,rfl⟩ := F.surjective x
  obtain ⟨y,rfl⟩ := F.surjective y
  obtain ⟨z,rfl⟩ := F.surjective z
  have e (a b) : F a * F b = F (a*b) := (F.map_mul' a b).symm
  rw [e,e,e,e,Model.mul_assoc' hD]

/-- Wechsel der mittleren Form: M darf jede Bilinearform mit Diagonale
mid + m² + C m sein. Die oberste Schicht wird passend nachgezogen. -/
theorem remid {D : Datum (Vec d) (Vec k)} (hD : D.Closed) (M : Vec d →+ Vec d →+ F2) (m : Vec d →+ F2)
    (hM : ∀ v, M v v = D.mid v v + m v * m v + D.sign v * m v) :
    ∃ T, (D.change M T).Closed ∧ Nonempty (Link 0 D (D.change M T)) := by
  obtain ⟨r,r0,hr⟩ := scalar_boundary (M + D.mid + tens m m + tens D.sign m) (by
    intro v
    change M v v + D.mid v v + m v * m v + D.sign v * m v = 0
    rw [hM]
    have two : (2 : F2) = 0 := by decide
    linear_combination (D.mid v v + m v * m v + D.sign v * m v) * two)
  let E : Vec d → Vec d → ℤ := fun u v => up (m u) * up (m v) - up (D.sign u) * up (m v)
    + up (r u) + D.eps u * up (r v) - up (r (u+v)) + up (M u v) - 1 * up (D.mid u v)
  have heps : ∀ u, ((D.eps u : ℤ) : F2) = 1 := by
    intro u; unfold Datum.eps; generalize D.sign u = c; revert c; decide
  have hE : ∀ u v, ∃ q, E u v = 2 * q := by
    intro u v
    have h1 : ((E u v : ℤ) : F2) = 0 := by
      have h2 : M u v + D.mid u v + m u * m v + D.sign u * m v = r u + r v + r (u+v) := hr u v
      simp only [E,Int.cast_sub,Int.cast_add,Int.cast_mul,up_cast,heps,one_mul]
      have two : (2 : F2) = 0 := by decide
      linear_combination h2 + (r u + r v - D.mid u v - D.sign u * m v) * two
    exact (cast_dvd _).mp h1
  choose q hq using hE
  let T : Vec d → Vec d → F2 := fun u v => D.top u v + (q u v : F2)
  have hq0 : ∀ v, q 0 v = 0 := by
    intro v
    have h1 := hq 0 v
    simp only [E,map_zero,up_zero,r0,zero_mul,Datum.eps,AddMonoidHom.zero_apply,zero_add,mul_zero] at h1
    omega
  have hq1 : ∀ v, q v 0 = 0 := by
    intro v
    have h1 := hq v 0
    simp only [E,map_zero,up_zero,r0,add_zero,mul_zero] at h1
    omega
  let L : Link 0 D (D.change M T) := {
    g := AddMonoidHom.id _
    g_injective := Function.injective_id
    phi := AddMonoidHom.id _
    phi_injective := Function.injective_id
    psi := 0
    bend := 0
    power := 1
    power_odd := rfl
    whole := fun _ => 0
    half := m
    quarter := fun v => up (r v)
    shift := fun _ => 0
    sign := fun _ => rfl
    act := fun _ _ => rfl
    tau := fun v x => by
      change D.tau v * x + D.act v 0 = _
      rw [map_zero,add_zero]
    form := fun u v => by
      change 0 + 0 + D.form u v = 0 + D.form u v + 0
      abel
    exact := fun u v => by
      change 0 + D.eps u * 0 + D.carry u v = 1 * D.carry u v + 0
      ring
    close := fun u v => by
      change (4:ℤ) ∣ E u v + 2 * up (D.tau u * (((0:ℤ) : F2) + 0 * m v) + D.act u 0 + T u v
        + D.top u v + 0)
      have h1 : D.tau u * (((0:ℤ) : F2) + 0 * m v) + D.act u 0 + T u v + D.top u v + 0 = (q u v : F2) := by
        rw [map_zero]
        simp only [T,Int.cast_zero]
        have two : (2 : F2) = 0 := by decide
        linear_combination D.top u v * two
      rw [h1,hq]
      have h2 := (cast_dvd (q u v + up (q u v : F2))).mp (by
        rw [Int.cast_add,up_cast,CharTwo.add_self_eq_zero])
      obtain ⟨c,hc⟩ := h2
      exact ⟨c,by linear_combination 2 * hc⟩ }
  refine ⟨T,L.closed hD (fun v => ?_) (fun v => ?_),⟨L⟩⟩
  · change D.top 0 v + (q 0 v : F2) = 0
    rw [hD.left,hq0]; rfl
  · change D.top v 0 + (q v 0 : F2) = 0
    rw [hD.right,hq1]; rfl

/-- Projektion auf einen Unterraum. -/
theorem exists_projection (R : Submodule F2 (Vec d)) :
    ∃ p : Vec d →ₗ[F2] Vec d, (∀ v, p v ∈ R) ∧ ∀ v ∈ R, p v = v := by
  obtain ⟨f,hf⟩ := R.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype R)
  exact ⟨R.subtype.comp f,fun v => (f v).2,fun v hv =>
    congrArg Subtype.val (LinearMap.congr_fun hf ⟨v,hv⟩)⟩

/-- Jedes abgeschlossene Datum ist zu einem flachen mit denselben Marken verbunden. -/
theorem flatten {D : Datum (Vec d) (Vec k)} (hD : D.Closed) :
    ∃ M T, (D.change M T).Closed ∧ (D.change M T).Flat ∧ Nonempty (Link 0 D (D.change M T)) := by
  obtain ⟨p,hp,hp'⟩ := exists_projection D.still
  let M1 := D.mid + tens D.line D.line + tens D.sign D.line
  let M2 : Vec d →+ Vec d →+ F2 := AddMonoidHom.mk' (fun u => (M1 (p u)).comp p.toAddMonoidHom) (by
    intro u v; refine AddMonoidHom.ext fun w => ?_
    change M1 (p (u+v)) (p w) = M1 (p u) (p w) + M1 (p v) (p w)
    rw [map_add,map_add,AddMonoidHom.add_apply])
  have sqr : ∀ y : F2, y * y = y := by decide
  have hz : ∀ v ∈ D.still, M1 v v = 0 := by
    intro v hv
    change D.mid v v + D.line v * D.line v + D.sign v * D.line v = 0
    rw [Datum.still_mid hD hv,sqr]
    have two : (2 : F2) = 0 := by decide
    linear_combination (D.line v + D.sign v * D.line v) * two
  obtain ⟨T,h1,h2⟩ := remid hD (M1 + M2) D.line (by
    intro v
    change M1 v v + M1 (p v) (p v) = _
    rw [hz _ (hp v),add_zero]; rfl)
  refine ⟨_,T,h1,⟨fun u hu v hv => ?_⟩,h2⟩
  change M1 u v + M1 (p u) (p v) = 0
  rw [hp' u hu,hp' v hv,CharTwo.add_self_eq_zero]

end Gruppen2048.Chain
