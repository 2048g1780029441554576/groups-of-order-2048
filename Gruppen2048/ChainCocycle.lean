module

public import Gruppen2048.ChainExact
public import Gruppen2048.CubicSplit
public import Gruppen2048.Quadratic

/-! # Normalform der getwisteten Kozykel mit Werten in ℤ/2^n

`normal`: jeder Kozykel modulo 2^(n+1) ist bis auf einen Korand die Summe eines
Diederübertrags `carry` und des 2^n-fachen einer Bilinearform.
-/

@[expose] public section

namespace Gruppen2048.Chain

open Gruppen2048.Binary (Vec)

variable {d k : ℕ}

theorem vec_twice (v : Vec d) : v + v = 0 := Binary.Third.twice v

/-- Ein normierter Kozykel über 𝔽₂ ist bis auf einen Korand bilinear. -/
theorem bilinear_split (f : Vec d → Vec d → Vec k) (hl : ∀ x, f 0 x = 0) (hr : ∀ x, f x 0 = 0)
    (ha : ∀ x y z, f x y + f (x+y) z = f y z + f x (y+z)) :
    ∃ (B : Vec d →+ Vec d →+ Vec k) (l : Vec d → Vec k), l 0 = 0 ∧
      ∀ x y, f x y + l (x+y) = B x y + l x + l y := by
  have tw : ∀ a : Vec k, a + a = 0 := vec_twice
  have move : ∀ a b : Vec k, a + b = 0 ↔ a = b := by
    intro a b
    rw [← tw b]; exact add_left_inj b
  have diag2 : ∀ u v, f (u+v) (u+v) = f u u + f v v + f u v + f v u := by
    intro u v
    have h1 := ha u v (u+v)
    have h2 := ha v v u
    rw [show v+(u+v) = u by rw [add_comm u v,← add_assoc,vec_twice,zero_add]] at h1
    rw [vec_twice,hl,add_zero,add_comm v u] at h2
    rw [h2]
    have h3 : f (u+v) (u+v) = f u v + (f u v + f (u+v) (u+v)) := by
      rw [← add_assoc,tw,zero_add]
    rw [h3,h1]
    calc _ = f u u + f u v + f v (u+v) := by abel
      _ = f u u + f u v + f v (u+v) + (f v u + f v u) := by rw [tw,add_zero]
      _ = _ := by abel
  have com : ∀ u u' v, f (u+u') v + f v (u+u') = (f u v + f v u) + (f u' v + f v u') := by
    intro u u' v
    have h1 := ha u u' v
    have h2 := ha v u u'
    have h3 := ha u v u'
    rw [add_comm v u] at h2
    rw [add_comm v u'] at h3
    rw [← move] at h1 h2 h3 ⊢
    have h4 : _ = (0 : Vec k) + 0 + 0 := congrArg₂ (·+·) (congrArg₂ (·+·) h1 h2) h3
    rw [add_zero,add_zero] at h4
    rw [← h4,← move]
    calc _ = (f u u' + f u u') + (f (u+v) u' + f (u+v) u') + (f u (u'+v) + f u (u'+v))
          + (f (u+u') v + f (u+u') v) + (f v (u+u') + f v (u+u')) + (f u v + f u v)
          + (f v u + f v u) + (f u' v + f u' v) + (f v u' + f v u') := by abel
      _ = 0 := by simp only [tw,add_zero]
  let q : Vec d → Vec k := fun v => f v v
  have pl : ∀ x y, Binary.pol q x y = f x y + f y x := by
    intro x y
    change f (x+y) (x+y) - f x x - f y y = _
    rw [diag2]; abel
  have hq := Binary.reconstruct q (hl 0) (by
    intro x y z
    rw [pl,pl,pl]; exact com x y z)
  let B : Vec d →+ Vec d →+ Vec k := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => Binary.bil (Binary.columns q) x y) (by
      intro y z
      simp only [Binary.bil,Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib])) (by
    intro x y; refine AddMonoidHom.ext fun z => ?_
    change Binary.bil _ (x+y) z = Binary.bil _ x z + Binary.bil _ y z
    simp only [Binary.bil,Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib])
  have hB : ∀ x, B x x = f x x := fun x => congrFun hq x
  obtain ⟨l,h0,h1⟩ := Binary.Third.split_diagonal (fun x y => f x y + B x y)
    (fun x => by simp [hl]) (fun x => by simp [hr]) (fun x y z => by
      simp only [map_add,AddMonoidHom.add_apply]
      have := ha x y z
      calc _ = (f x y + f (x+y) z) + (B x y + B x z + B y z) := by abel
        _ = _ := by rw [this]; abel) (fun x => by
      change f x x + B x x = 0
      rw [hB,tw])
  refine ⟨B,l,h0,fun x y => ?_⟩
  have h2 := h1 x y
  calc _ = (f x y + B x y + l (x+y)) + B x y := by
        rw [show f x y + B x y + l (x+y) + B x y = f x y + l (x+y) + (B x y + B x y) by abel,tw,add_zero]
    _ = _ := by rw [h2]; abel

/-- Das Vorzeichen zu einer Linearform. -/
def sgn (c : Vec d →+ F2) (u : Vec d) : ℤ := 1 - 2 * up (c u)

/-- Der Diederübertrag zu Vorzeichen c und Wurzel l. -/
def dih (c l : Vec d →+ F2) (u v : Vec d) : ℤ :=
  up (l u * l v) * (1 - up (c u)) - up (c u) * (1 - up (l u)) * up (l v)

/-- Getwisteter Kozykel modulo n. -/
def Twisted (c : Vec d →+ F2) (n : ℤ) (b : Vec d → Vec d → ℤ) : Prop :=
  ∀ u v w, n ∣ b u v + b (u+v) w - sgn c u * b v w - b u (v+w)

def basic (c l : Vec d →+ F2) : Datum (Vec d) F2 := ⟨c,l,0,0,0,0,0⟩

theorem dih_assoc (c l : Vec d →+ F2) (u v w : Vec d) :
    dih c l u v + dih c l (u+v) w - sgn c u * dih c l v w - dih c l u (v+w) = 0 := by
  have := (basic c l).carry_assoc u v w
  change dih c l u v + dih c l (u+v) w = sgn c u * dih c l v w + dih c l u (v+w) at this
  linarith

theorem two_dih (c l : Vec d →+ F2) (u v : Vec d) :
    2 * dih c l u v = up (l u) + sgn c u * up (l v) - up (l (u+v)) :=
  (basic c l).two_carry u v

theorem sgn_add (c : Vec d →+ F2) (u v : Vec d) : sgn c (u+v) = sgn c u * sgn c v :=
  (basic c c).eps_add u v

theorem dih_diag (c l : Vec d →+ F2) (v : Vec d) :
    ((dih c l v v : ℤ) : F2) = (l v + c v) * l v := (basic c l).carry_cast v v

theorem dih_left (c l : Vec d →+ F2) (v : Vec d) : dih c l 0 v = 0 := by simp [dih]
theorem dih_right (c l : Vec d →+ F2) (v : Vec d) : dih c l v 0 = 0 := by simp [dih]

theorem cast_dvd (n : ℤ) : ((n : ℤ) : F2) = 0 ↔ (2:ℤ) ∣ n := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl

theorem dich (a : F2) : a = 0 ∨ a = 1 := by revert a; decide

/-- Eine Funktion, die auf dem Kern von c additiv ist, stimmt dort mit einer Linearform überein. -/
theorem extend_line (c : Vec d →+ F2) (q : Vec d → F2)
    (hq : ∀ u v, c u = 0 → c v = 0 → q (u+v) = q u + q v) :
    ∃ l : Vec d →+ F2, ∀ v, c v = 0 → l v = q v := by
  by_cases hy : ∃ y, c y = 1
  · obtain ⟨y,hy⟩ := hy
    let m : Vec d → Vec d := fun v => if c v = 0 then v else v + y
    have h11 : (1 : F2) + 1 = 0 := by decide
    have h10 : ¬ (1 : F2) = 0 := by decide
    have hm : ∀ v, c (m v) = 0 := by
      intro v
      simp only [m]
      rcases dich (c v) with h | h
      · rw [ite_eq_left h,h]
      · rw [ite_eq_right (by rw [h]; exact h10),map_add,h,hy,h11]
    have ha : ∀ u v, m (u+v) = m u + m v := by
      intro u v
      simp only [m,map_add]
      rcases dich (c u) with h | h <;> rcases dich (c v) with h' | h' <;>
        simp only [h,h',h11,h10,add_zero,zero_add,ite_true,ite_false]
      · abel
      · abel
      · calc u + v = u + v + (y + y) := by rw [vec_twice,add_zero]
          _ = _ := by abel
    exact ⟨AddMonoidHom.mk' (fun v => q (m v)) (fun u v => by rw [ha,hq _ _ (hm u) (hm v)]),
      fun v hv => by change q (m v) = q v; simp only [m,ite_eq_left hv]⟩
  · have hz : ∀ v, c v = 0 := fun v => (dich (c v)).resolve_right (fun h => hy ⟨v,h⟩)
    exact ⟨AddMonoidHom.mk' q (fun u v => hq u v (hz u) (hz v)),fun _ _ => rfl⟩

/-- Ein Schritt: modulo vier ist die Diagonale die eines Diederübertrags. -/
theorem step (c : Vec d →+ F2) (b : Vec d → Vec d → ℤ) (hl : ∀ v, b 0 v = 0) (hr : ∀ v, b v 0 = 0)
    (hb : Twisted c 4 b) :
    ∃ (l : Vec d →+ F2) (s : Vec d → ℤ) (b' : Vec d → Vec d → ℤ), s 0 = 0 ∧
      ∀ u v, b u v = dih c l u v + (s u + sgn c u * s v - s (u+v)) + 2 * b' u v := by
  have s0 : ∀ v, c v = 0 → sgn c v = 1 := fun v h => by simp [sgn,h]
  have hadd : ∀ u v, c u = 0 → c v = 0 →
      ((b (u+v) (u+v) : ℤ) : F2) = (b u u : F2) + (b v v : F2) := by
    intro u v hu hv
    have huv : c (u+v) = 0 := by rw [map_add,hu,hv,add_zero]
    have h1 := hb u u v
    have h2 := hb v u u
    have h3 := hb u v u
    have h4 := hb u v (u+v)
    have h5 := hb v v u
    rw [show v+(u+v) = u by rw [add_comm u v,← add_assoc,vec_twice,zero_add]] at h4
    rw [vec_twice,hl] at h1 h5
    rw [vec_twice,hr] at h2
    rw [add_comm v u] at h2 h3 h5
    rw [s0 u hu] at h1 h3 h4
    rw [s0 v hv] at h2 h5
    rw [← sub_eq_zero,← Int.cast_add,← Int.cast_sub,cast_dvd]
    omega
  obtain ⟨l,hl'⟩ := extend_line c (fun v => (b v v : F2)) hadd
  have hdiag : ∀ v, ((b v v : ℤ) : F2) = (l v + c v) * l v := by
    intro v
    rcases dich (c v) with h | h
    · rw [h,add_zero,hl' v h]
      generalize ((b v v : ℤ) : F2) = a; revert a; decide
    · have h1 := hb v v v
      rw [vec_twice,hl,hr] at h1
      have h2 : sgn c v = -1 := by simp only [sgn,h]; rfl
      rw [h2] at h1
      have h3 : ((b v v : ℤ) : F2) = 0 := by rw [cast_dvd]; omega
      rw [h3,h]; generalize l v = a; revert a; decide
  have hsg : ∀ v, ((sgn c v : ℤ) : F2) = 1 := by
    intro v; unfold sgn; generalize c v = a; revert a; decide
  obtain ⟨t,t0,ht⟩ := Binary.Third.split_diagonal
    (fun u v => (fun _ => ((b u v - dih c l u v : ℤ) : F2) : Vec 1))
    (fun v => by funext _; simp [hl,dih_left]) (fun v => by funext _; simp [hr,dih_right])
    (fun u v w => by
      funext _
      have h1 := hb u v w
      have h2 := dih_assoc c l u v w
      have h3 : (2:ℤ) ∣ (b u v - dih c l u v) + (b (u+v) w - dih c l (u+v) w)
          - sgn c u * (b v w - dih c l v w) - (b u (v+w) - dih c l u (v+w)) := by
        have : (2:ℤ) ∣ 4 := ⟨2,rfl⟩
        convert this.trans h1 using 1
        linear_combination -h2
      have h4 := (cast_dvd _).mpr h3
      rw [Int.cast_sub,Int.cast_sub,Int.cast_add,Int.cast_mul,hsg,one_mul,sub_sub,sub_eq_zero] at h4
      exact h4) (fun v => by
      funext _
      change ((b v v - dih c l v v : ℤ) : F2) = 0
      rw [Int.cast_sub,hdiag,dih_diag,sub_self])
  have key : ∀ u v, (2:ℤ) ∣ b u v - dih c l u v - (up (t u 0) + sgn c u * up (t v 0) - up (t (u+v) 0)) := by
    intro u v
    rw [← cast_dvd]
    have h1 : ((b u v - dih c l u v : ℤ) : F2) + t (u+v) 0 = t u 0 + t v 0 := congrFun (ht u v) 0
    rw [Int.cast_sub,Int.cast_sub (up _ + _),Int.cast_add,Int.cast_mul,hsg,up_cast,up_cast,up_cast]
    linear_combination h1 - (0:F2)
  choose b' hb' using key
  refine ⟨l,fun v => up (t v 0),b',?_,fun u v => ?_⟩
  · change up (t 0 0) = 0
    rw [t0]; rfl
  · linear_combination hb' u v

/-- Normalform modulo 2^(n+1). -/
theorem normal (c : Vec d →+ F2) (n : ℕ) (b : Vec d → Vec d → ℤ)
    (hl : ∀ v, b 0 v = 0) (hr : ∀ v, b v 0 = 0) (hb : Twisted c (2^(n+1)) b) :
    ∃ (l : Vec d →+ F2) (s : Vec d → ℤ) (B : Vec d →+ Vec d →+ F2) (r : Vec d → Vec d → ℤ), s 0 = 0 ∧
      ∀ u v, b u v = dih c l u v + (s u + sgn c u * s v - s (u+v)) + 2^n * up (B u v)
        + 2^(n+1) * r u v := by
  induction n generalizing b with
  | zero =>
    have hsg : ∀ v, ((sgn c v : ℤ) : F2) = 1 := by
      intro v; unfold sgn; generalize c v = a; revert a; decide
    obtain ⟨B,t,t0,ht⟩ := bilinear_split (fun u v => (fun _ => ((b u v : ℤ) : F2) : Vec 1))
      (fun v => by funext _; simp [hl]) (fun v => by funext _; simp [hr]) (fun u v w => by
        funext _
        have h1 := (cast_dvd _).mpr (by simpa using hb u v w)
        rw [Int.cast_sub,Int.cast_sub,Int.cast_add,Int.cast_mul,hsg,one_mul,sub_sub,sub_eq_zero] at h1
        exact h1)
    let ev : Vec 1 →+ F2 := Pi.evalAddMonoidHom _ 0
    let B' : Vec d →+ Vec d →+ F2 := AddMonoidHom.mk' (fun u => ev.comp (B u)) (by
      intro u v; ext w; simp)
    have key : ∀ u v, (2:ℤ) ∣ b u v - (up (t u 0) + sgn c u * up (t v 0) - up (t (u+v) 0))
        - up (B' u v) := by
      intro u v
      rw [← cast_dvd]
      have h1 : ((b u v : ℤ) : F2) + t (u+v) 0 = B' u v + t u 0 + t v 0 := congrFun (ht u v) 0
      have h2 : ((b u v : ℤ) : F2) = B' u v + t u 0 + t v 0 - t (u+v) 0 := by rw [← h1]; ring
      rw [Int.cast_sub,Int.cast_sub,Int.cast_sub,Int.cast_add,Int.cast_mul,hsg,up_cast,up_cast,up_cast,
        up_cast,h2]
      ring
    choose r hr using key
    refine ⟨0,fun v => up (t v 0),B',r,?_,fun u v => ?_⟩
    · change up (t 0 0) = 0
      rw [t0]; rfl
    · have : dih c 0 u v = 0 := by simp [dih]
      rw [this]; linear_combination hr u v
  | succ n ih =>
    have h4 : (4:ℤ) ∣ 2^(n+1+1) := ⟨2^n,by ring⟩
    obtain ⟨l,s,b',s0,h1⟩ := step c b hl hr (fun u v w => h4.trans (hb u v w))
    obtain ⟨m,s',B,r,s0',h2⟩ := ih b'
      (fun v => by have := h1 0 v; simp [hl,dih_left,s0,sgn] at this; exact this)
      (fun v => by have := h1 v 0; simp [hr,dih_right,s0] at this; exact this) (by
      intro u v w
      have h3 := hb u v w
      rw [h1,h1,h1,h1] at h3
      have h5 := dih_assoc c l u v w
      have h6 := sgn_add c u v
      rw [show u+(v+w) = u+v+w from (add_assoc _ _ _).symm] at h3
      have h7 : (2^(n+1) * 2 : ℤ) ∣ (b' u v + b' (u+v) w - sgn c u * b' v w - b' u (v+w)) * 2 := by
        rw [← pow_succ]
        convert h3 using 1
        rw [h6]
        linear_combination -h5
      exact (mul_dvd_mul_iff_right (by decide)).mp h7)
    refine ⟨l,fun v => s v + up (m v) + 2 * s' v,B,r,?_,fun u v => ?_⟩
    · change s 0 + up (m 0) + 2 * s' 0 = 0
      rw [s0,s0',map_zero]; rfl
    · have h3 := two_dih c m u v
      rw [h1,h2]
      linear_combination h3

end Gruppen2048.Chain
