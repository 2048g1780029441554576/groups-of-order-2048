module
public import Gruppen2048.FlatVMultiply

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

variable {i : Index} {p : Triple i.N}

def score (x : Addr i) := imgNum (actionImg i x)
def markedBit (x : Addr i) := ((book i).tagAt x).1.val % 2

theorem score_eq (x : Addr i) : weight (act x) = score x := by
  change imgNum (view (act x)) = _
  rw [act_view];rfl

theorem mark_bit (x : Addr i) (h : Marked (act x)) : markedBit x ≠ 0 := by
  have ht := ((book_test i).1.2 x).1
  have hh := ledger_checked i ((book i).tagAt x)
  simp only [SeedTest,ht,↓reduceIte] at hh
  intro he
  have ha := hh.2.2.2 he
  change (FaceMark (actionImg i x)).flag = false ∧ 3 ≤ L.dep (FaceMark (actionImg i x)).low at ha
  rw [← act_view] at ha
  apply h
  rw [map_pow]
  exact even_floor ha.1 ha.2

structure Limits (x y z : Addr i) : Prop where
  xy : score x ≤ score y
  yz : score y ≤ score z
  nz : markedBit x ≠ 0 ∨ markedBit y ≠ 0 ∨ markedBit z ≠ 0
  rx : occupied x y ∧ score y ≤ score (composeAt x y)
  rz : occupied x z ∧ score z ≤ score (composeAt x z)
  ry : occupied y z ∧ score z ≤ score (composeAt y z)
  ru : occupied (composeAt x y) z ∧ score z ≤ score (composeAt (composeAt x y) z)

theorem direct_limit (hp : Valid p) (e : Pairs i (pairTable i)) (hi : Active i) {x y : Addr i}
    {a b : p.M} (hx : Carries p a (act x)) (hy : Carries p b (act y))
    (hl : Lower (act y) ((act x).comp (act y))) :
    occupied x y ∧ score y ≤ score (composeAt x y) := by
  have hh := must_fill hp e hx hy
  refine ⟨hh,?_⟩
  rw [← score_eq,← score_eq,← comp_eq e hh]
  apply hl _ (comp_phi e x y)
  rw [comp_eq e hh];exact (act_normal hi _).2

theorem shift_comp (a b : i.N →* i.N) (k : i.N) :
    (shifted a k).comp b = shifted (a.comp b) k := rfl

theorem Ordered.limits (h : Ordered p) (e : Pairs i (pairTable i)) {x y z : Addr i}
    (hx : p.r.α = act x) (hy : p.s.α = act y) (hz : p.t.α = act z) : Limits x y z := by
  have ha : Carries p p.X (act x) := hx ▸ (show Carries p p.X p.r.α from p.own.one.push)
  have hb : Carries p p.Y (act y) := hy ▸ (show Carries p p.Y p.s.α from p.own.two.push)
  have hc : Carries p p.Z (act z) := hz ▸ (show Carries p p.Z p.t.α from p.own.three.push)
  have hi := h.active_index
  have xy := direct_limit h.toValid e hi ha hb (by rw [← hx,← hy];exact h.yx)
  have u := comp_carry e ha hb xy.1
  refine ⟨by rw [← score_eq,← score_eq,← hx,← hy];exact h.xy,
    by rw [← score_eq,← score_eq,← hy,← hz];exact h.yz,?_,xy,
    direct_limit h.toValid e hi ha hc (by rw [← hx,← hz];exact h.zx),
    direct_limit h.toValid e hi hb hc (by rw [← hy,← hz];exact h.zy),
    direct_limit h.toValid e hi u hc ?_⟩
  · have hm := h.mark
    rw [hx,hy,hz] at hm
    exact hm.imp (mark_bit x) (Or.imp (mark_bit y) (mark_bit z))
  intro k hk hn
  rw [← comp_eq e xy.1,shift_comp,shift_shift] at hn ⊢
  have hl := h.zxy
  rw [hx,hy,hz] at hl
  exact hl _ (mul_mem hk (comp_phi e x y)) hn

theorem Ordered.cover (h : Ordered p) (e : Pairs i (pairTable i)) :
    ∃ x y z : Addr i, Limits x y z ∧ p.r.α = act x ∧ p.s.α = act y ∧ p.t.α = act z := by
  obtain ⟨x,y,z,hx,hy,hz⟩ := h.listed
  exact ⟨x,y,z,h.limits e (act_eq hx) (act_eq hy) (act_eq hz),act_eq hx,act_eq hy,act_eq hz⟩
end Gruppen2048.Flat.V
