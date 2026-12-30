module

public import Gruppen2048.ChainLink

/-! # Getwistete Kozykel über ℤ und ihre Reduktion -/

@[expose] public section

namespace Gruppen2048.Chain

variable {V K : Type} [AddCommGroup V] [AddCommGroup K]

theorem two_up_mul (a c : F2) : up (a+c) = up a + up c - 2 * up (a*c) := up_add a c

/-- Eine Linearform, die auf dem Kern von c verschwindet, ist null oder c. -/
theorem line_of_kernel (c l : V →+ F2) (hl : ∀ v, c v = 0 → l v = 0) :
    l = 0 ∨ l = c := by
  by_cases hc : ∃ y, c y = 1
  · obtain ⟨y,hy⟩ := hc
    have key : ∀ v, l v = l y * c v := by
      intro v
      have dich : ∀ a : F2, a = 0 ∨ a = 1 := by decide
      rcases dich (c v) with h | h
      · rw [hl v h,h,mul_zero]
      · have := hl (v+y) (by rw [map_add,h,hy]; decide)
        rw [map_add] at this
        rw [h,mul_one]
        revert this; generalize l v = a; generalize l y = b; revert a b; decide
    have dich : ∀ a : F2, a = 0 ∨ a = 1 := by decide
    rcases dich (l y) with h | h
    · left; ext v; rw [key,h,zero_mul]; rfl
    · right; ext v; rw [key,h,one_mul]
  · left; ext v
    refine hl v ?_
    have dich : ∀ a : F2, a = 0 ∨ a = 1 := by decide
    exact (dich (c v)).resolve_right (fun h => hc ⟨v,h⟩)

/-- Der Übertrag hängt bis auf einen ganzen Korand nur von der Bahn der Wurzel ab. -/
theorem exists_exact (D D' : Datum V K) (g : V →+ V) (R : ℤ) (hR : (R : F2) = 1)
    (hs : ∀ v, D'.sign (g v) = D.sign v)
    (hr : ∀ v, D.sign v = 0 → D'.root (g v) = D.root v) :
    ∃ S : V → ℤ, ∀ u v, S u + D.eps u * S v + D'.carry (g u) (g v) =
      R * D.carry u v + S (u+v) := by
  obtain ⟨r,hr2⟩ : ∃ r, R = 2*r+1 := by
    refine ⟨R/2,?_⟩
    have : ¬ (2:ℤ) ∣ R := by
      rintro ⟨c,hc⟩
      rw [hc,Int.cast_mul,show ((2:ℤ) : F2) = 0 by decide,zero_mul] at hR
      exact absurd hR (by decide)
    omega
  have cases := line_of_kernel D.sign (D'.root.comp g + D.root) (by
    intro v hv
    change D'.root (g v) + D.root v = 0
    rw [hr v hv,CharTwo.add_self_eq_zero])
  have hc : ∀ u v, 2 * D'.carry (g u) (g v) =
      up (D'.root (g u)) + D.eps u * up (D'.root (g v)) - up (D'.root (g (u+v))) := by
    intro u v
    rw [D'.two_carry,map_add g]
    simp only [Datum.eps,hs]
  rcases cases with h | h
  · refine ⟨fun v => r * up (D.root v),fun u v => ?_⟩
    have e : ∀ v, D'.root (g v) = D.root v := by
      intro v
      have : D'.root (g v) + D.root v = 0 := DFunLike.congr_fun h v
      exact CharTwo.add_eq_zero.mp this
    have h1 := hc u v
    rw [e,e,e,← D.two_carry] at h1
    have h2 := D.two_carry u v
    rw [hr2]
    have h3 : D'.carry (g u) (g v) = D.carry u v := by omega
    linear_combination h3 - r * h2
  · refine ⟨fun v => r * up (D.root v) + up (D.root v * D.sign v),fun u v => ?_⟩
    have e : ∀ v, up (D'.root (g v)) = up (D.root v) + up (D.sign v) - 2 * up (D.root v * D.sign v) := by
      intro v
      have : D'.root (g v) + D.root v = D.sign v := DFunLike.congr_fun h v
      have : D'.root (g v) = D.root v + D.sign v := by
        rw [← this,add_comm,add_assoc,CharTwo.add_self_eq_zero,add_zero]
      rw [this,up_add]
    have h1 := hc u v
    rw [e,e,e] at h1
    have h2 := D.two_carry u v
    have h3 : up (D.sign u) + D.eps u * up (D.sign v) - up (D.sign (u+v)) = 0 := by
      rw [map_add,Datum.eps]
      generalize D.sign u = a; generalize D.sign v = b; revert a b; decide
    rw [hr2]
    have h4 : 2 * (r * up (D.root u) + up (D.root u * D.sign u)
        + D.eps u * (r * up (D.root v) + up (D.root v * D.sign v)) + D'.carry (g u) (g v)) =
        2 * ((2*r+1) * D.carry u v + (r * up (D.root (u+v)) + up (D.root (u+v) * D.sign (u+v)))) := by
      linear_combination h1 - (2*r+1) * h2 + h3
    exact mul_left_cancel₀ (by decide) h4

/-- Ein getwisteter Homomorphismus modulo 2^(h+1) ist bis auf einen ganzen
getwisteten Homomorphismus das 2^h-fache einer Linearform. -/
theorem crossed (c : V →+ F2) (hV : ∀ v : V, v+v=0) (h : ℕ) (d : V → ℤ)
    (hd : ∀ u v, (2^(h+1) : ℤ) ∣ d u + (1 - 2 * up (c u)) * d v - d (u+v)) :
    ∃ (j : ℤ) (m : V →+ F2), ∀ v, (2^(h+1) : ℤ) ∣ d v - j * up (c v) - 2^h * up (m v) := by
  have hc : ∀ j : ℤ, ∀ u v, j * up (c u) + (1 - 2 * up (c u)) * (j * up (c v)) = j * up (c (u+v)) := by
    intro j u v
    rw [map_add,up_add,up_mul]; ring
  have hp : (2:ℤ)^(h+1) = 2^h * 2 := pow_succ _ _
  have pull : ∃ j : ℤ, ∀ v, (2^h : ℤ) ∣ d v - j * up (c v) := by
    have hz : (2^(h+1) : ℤ) ∣ d 0 := by simpa using hd 0 0
    have base : ∀ v, c v = 0 → (2^h : ℤ) ∣ d v := by
      intro v hv
      have h1 := hd v v
      rw [hV,hv,up_zero] at h1
      have h2 := dvd_add h1 hz
      have h3 : (2^h * 2 : ℤ) ∣ d v * 2 := by
        rw [← hp]; convert h2 using 1; ring
      exact (mul_dvd_mul_iff_right (by decide)).mp h3
    have dich : ∀ a : F2, a = 0 ∨ a = 1 := by decide
    by_cases hy : ∃ y, c y = 1
    · obtain ⟨y,hy⟩ := hy
      refine ⟨d y,fun v => ?_⟩
      rcases dich (c v) with hv | hv
      · rw [hv,up_zero,mul_zero,sub_zero]; exact base v hv
      · have hvy : c (v+y) = 0 := by rw [map_add,hv,hy]; decide
        have h1 := hd (v+y) y
        rw [hvy,add_assoc,hV,add_zero,up_zero] at h1
        have h2 := (Dvd.intro 2 hp.symm : (2^h:ℤ) ∣ 2^(h+1)).trans h1
        have h3 := dvd_sub (base _ hvy) h2
        rw [hv,show up 1 = 1 by decide]
        convert h3 using 1; ring
    · refine ⟨0,fun v => ?_⟩
      rw [zero_mul,sub_zero]
      exact base v ((dich (c v)).resolve_right (fun h => hy ⟨v,h⟩))
  obtain ⟨j,hj⟩ := pull
  choose q hq using hj
  have hne : (2:ℤ)^h ≠ 0 := pow_ne_zero _ (by decide)
  have hq2 : ∀ u v, ((q (u+v) : ℤ) : F2) = (q u : F2) + (q v : F2) := by
    intro u v
    have h1 := hd u v
    have h2 : d u + (1 - 2 * up (c u)) * d v - d (u+v) =
        2^h * (q u + (1 - 2 * up (c u)) * q v - q (u+v)) := by
      linear_combination hq u + (1 - 2 * up (c u)) * hq v - hq (u+v) + hc j u v
    rw [h2,hp] at h1
    have h3 := (mul_dvd_mul_iff_left hne).mp h1
    have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by exact_mod_cast h3)
    simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_one,
      show ((2:ℤ) : F2) = 0 by decide,zero_mul,sub_zero,one_mul] at h4
    exact (sub_eq_zero.mp h4).symm
  refine ⟨j,AddMonoidHom.mk' (fun v => (q v : F2)) hq2,fun v => ?_⟩
  change (2^(h+1) : ℤ) ∣ d v - j * up (c v) - 2^h * up (q v : F2)
  rw [hq,hp,← mul_sub]
  refine mul_dvd_mul_left _ ?_
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (q v - up (q v : F2)) 2).mp (by
    rw [Int.cast_sub,up_cast,sub_self])
  exact_mod_cast this

end Gruppen2048.Chain
