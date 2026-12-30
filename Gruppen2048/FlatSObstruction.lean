module
public import Gruppen2048.FlatSAlign

/-! Die Assoziativität für je zwei Vertreter erzwingt die Ebenen. -/

@[expose] public section
namespace Gruppen2048.Flat.S

open Binary
variable {i : I} {d : ℕ} {t : Vec d → U}

def alter (a : K i) (e : Bool) := if e then a*v else a
def fit (i : I) (a b : U) : Bool :=
  let D := corr i a b * (corr i b a)⁻¹
  corr i a a == act a D * D * act b (corr i a a)

set_option maxHeartbeats 8000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem fit_test : ∀ i a b e f g,
    let D := alter (corr i a b) e * (alter (corr i b a) f)⁻¹
    ; alter (corr i a a) g = act a D * D * act b (alter (corr i a a) g) →
      fit i a b = true := by decide +kernel

theorem plane_test : ∀ i a b c, B a = true → C b = true → ok i true c = false →
    fit i b c = true → fit i c b = true →
    fit i a b = true → fit i b a = true →
    fit i a c = true → fit i c a = true →
    fit i (add a b) c = true → fit i c (add a b) = true →
    fit i (add a c) b = true → fit i b (add a c) = true →
    fit i (add b c) a = true → fit i a (add b c) = true → False := by decide +kernel

variable (p : Factor (action i ∘ t))

include p in
theorem normalized (x y : Vec d) :
    t (x+y) = add (t x) (t y) ∧
    ∃ e, p.f x y = alter (corr i (t x) (t y)) e := by
  let c := corr i (t x) (t y)
  let h := c⁻¹ * p.f x y
  have hh (k : K i) : h * act (t (x+y)) k = act (add (t x) (t y)) k * h := by
    have hc : act (t x) (act (t y) k) * c = c * act (add (t x) (t y)) k := cross _ _ _
    have hf : act (t x) (act (t y) k) * p.f x y = p.f x y * act (t (x+y)) k :=
      p.cross x y k
    unfold h
    rw [mul_assoc,← hf,← mul_assoc,← mul_assoc]
    congr 1
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← hc,mul_inv_cancel_right]
  have ht := uniq i h _ _ (hh w) (hh z)
  refine ⟨ht,?_⟩
  have hz (k : K i) : h * k = k * h := by
    obtain ⟨l,rfl⟩ := (action i (t (x+y))).surjective k
    change h * act (t (x+y)) l = act (t (x+y)) l * h
    rw [hh,ht]
  rcases center i h (hz w) (hz z) with he|he
  · exact ⟨false,(inv_mul_eq_one.mp he).symm⟩
  exact ⟨true,inv_mul_eq_iff_eq_mul.mp he⟩

include p in
theorem compatible (x y : Vec d) : fit i (t x) (t y) = true := by
  let D := p.f x y * (p.f y x)⁻¹
  have h₁ := p.assoc x x y
  have h₂ := p.assoc x y x
  have h₃ := p.assoc y x x
  rw [Third.twice,p.left,mul_one] at h₁
  rw [add_comm y x] at h₂
  rw [Third.twice,p.right,mul_one,add_comm y x] at h₃
  have hh : p.f x x = (action i (t x)) D * D * (action i (t y)) (p.f x x) := by
    simp only [Function.comp_apply] at h₁ h₂ h₃
    rw [← h₃,h₁,mul_assoc]
    have h₄ : D * (p.f y x * p.f (x+y) x) = p.f x y * p.f (x+y) x := by
      unfold D
      group
    rw [h₄,h₂]
    unfold D
    rw [map_mul,map_inv]
    group
  change p.f x x = act (t x) D * D * act (t y) (p.f x x) at hh
  obtain ⟨e,he⟩ := (normalized p x y).2
  obtain ⟨f,hf⟩ := (normalized p y x).2
  obtain ⟨g,hg⟩ := (normalized p x x).2
  unfold D at hh
  rw [he,hf,hg] at hh
  exact fit_test i (t x) (t y) e f g hh

include p in
theorem planes (ht : t 0 = 0) (hm : ∃ x, B (t x) = true) : LabelsOk i t := by
  have h (x y) := (normalized p x y).1
  refine ⟨ht,h,?_⟩
  by_cases hb : ∀ x, C (t x) = false
  · exact ⟨false,fun x => by simp [ok,hb x]⟩
  push Not at hb
  obtain ⟨x,hx⟩ := hm
  obtain ⟨y,hy⟩ := hb
  refine ⟨true,fun z => ?_⟩
  by_contra! hz
  apply plane_test i (t x) (t y) (t z) hx (by simpa using hy) (by simpa using hz)
  all_goals try simp only [← h]
  all_goals exact compatible p _ _

end Gruppen2048.Flat.S
