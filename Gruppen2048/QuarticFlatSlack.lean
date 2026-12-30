module

public import Gruppen2048.QuarticFlatFibre
public import Gruppen2048.QuarticFlatDivide

/-! Exactly the shears into the radical can identify two corrections. For a line this gives one product and a multiple of q. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base

open Third

variable {d e : ℕ} {a : Base d e} {j : a.Q → a.Q → F} {f k : Vec d → Vec d → F}

theorem adjustment_add (h : a.Law j) (T : Vec d →ₗ[F] Vec e) (x : a.Q)
    (hx : a.c x = 0) (v) : a.adjustment j T (firstFactor a.S v * x) =
      a.pair j (T x.2) v + a.adjustment j T x := by
  have he : (firstFactor a.S v * x).2 = x.2 := by rw [tap_mul]
  rw [adjustment,he,mix,skew_mul h (a.first _) (a.kills (a.first _)) hx]
  unfold adjustment mix pair
  abel

theorem radial_iff (h : a.Law j) (hn : a.Strong j) (hf : Normal f) (hk : Normal k) :
    Code.sheet (correct h hn hf) = Code.sheet (correct h hn hk) ↔
      ∃ (T : Vec d →ₗ[F] Vec e) (L : Covec e), ∀ v, a.C v = 0 →
        alternating h (T v) = 0 ∧
        f v v - k v v = a.adjustment j T (0,v) + L (quad a.S v) := by
  rw [correct_eq]
  refine exists_congr fun T => exists_congr fun L => ⟨fun he v hv => ?_,fun he x hx => ?_⟩
  · let x : a.Q := (0,v)
    refine ⟨LinearMap.ext fun w => ?_,he x hv⟩
    have hh := he (firstFactor a.S w * x) (by rw [a.mul,a.kills (a.first w),zero_add]; exact hv)
    rw [adjustment_add h T x hv w,tap_mul] at hh
    have ht := he x hv
    change a.pair j (T x.2) w = 0
    dsimp only at hh
    linear_combination ht - hh
  · let y : a.Q := (0,x.2)
    have ht : firstFactor a.S x.1 * y = x := by rw [tap_mul]; simp [y]; rfl
    obtain ⟨hh,hu⟩ := he x.2 hx
    have ha := adjustment_add h T y hx x.1
    rw [ht,show a.pair j (T y.2) x.1 = 0 from LinearMap.congr_fun hh x.1,zero_add] at ha
    rw [ha]
    exact hu

namespace Single

variable (b : Single a j)

theorem radical (w) (hm : ∀ v, a.pair j b.r v = 0) (he : e = 3) (hn : a.Strong j) :
    alternating b.law w = 0 ↔ w = 0 ∨ w = b.r := by
  subst e
  obtain ⟨r,_,hr⟩ := one_radical (alternating b.law) (alternating_diag b.law)
    (fun x y => pair_swap x y) (alternating_nonzero b.law hn)
  have hn' : b.r ≠ 0 := by
    intro hz
    exact one_ne_zero (b.lr.symm.trans (by rw [hz,map_zero]))
  have h0 := ((hr b.r).mp (LinearMap.ext hm)).resolve_left hn'
  rw [h0]
  exact hr w

theorem middle_killed (v) : a.pair j b.r v = 0 :=
  (b.mark _ (a.kills (a.first v))).trans (map_zero b.n)

theorem adjust_line {T : Vec d →ₗ[F] Vec e} {v} (hv : a.C v = 0) {t : F} (ht : T v = t • b.r) :
    a.adjustment j T (0,v) = b.s*t*t + b.n v*t := by
  change a.middleSquare j (T v) + a.mix j (T v) (0,v) = _
  unfold Base.mix middleSquare
  rw [ht,b.square_line,b.skew_line _ _ hv,mul_assoc,scalar_square,
    mul_comm b.s,mul_comm (b.n v)]

theorem slack (he : e = 3) (hn : a.Strong j) (hf : Normal f) (hk : Normal k) :
    Code.sheet (correct b.law hn hf) = Code.sheet (correct b.law hn hk) ↔
      ∃ (t : Covec d) (c : F), ∀ v, a.C v = 0 →
        f v v - k v v = (b.s*t v*t v + b.n v*t v) + c*b.q v := by
  rw [radial_iff]
  constructor
  · rintro ⟨T,L,hT⟩
    refine ⟨b.L.comp T,L b.r,fun v hv => ?_⟩
    obtain ⟨hr,hh⟩ := hT v hv
    have ht : T v = b.L (T v) • b.r := by
      rcases (b.radical _ b.middle_killed he hn).mp hr with h|h
      · rw [h,map_zero,zero_smul]
      rw [h,b.lr,one_smul]
    rw [hh,b.adjust_line hv ht,b.diag hv,map_smul,smul_eq_mul,mul_comm (b.q v)]
    rfl
  rintro ⟨t,c,ht⟩
  refine ⟨t.smulRight b.r,c • b.L,fun v hv => ?_⟩
  have ht' : (t.smulRight b.r) v = t v • b.r := rfl
  refine ⟨?_,?_⟩
  · rw [ht',map_smul,show alternating b.law b.r = 0 from LinearMap.ext b.middle_killed,
      smul_zero]
  · rw [ht _ hv,b.adjust_line hv ht']
    rfl

end Single

end Gruppen2048.Binary.Fourth.Flat.Base
