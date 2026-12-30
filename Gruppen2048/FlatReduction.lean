module

public import Gruppen2048.FlatRank
public import Gruppen2048.FlatTables

/-! Zusammenfassung für e=2. Die unbekannte Gruppe zerfällt in einen
Kern, einen kleinen Raum verschiedener Konjugationen und die freie
quadratische Faser. Der Ausgangspunkt der Faser darf beliebig gewählt werden. -/

@[expose] public section

namespace Gruppen2048.Flat

open scoped commutatorElement
open Binary Chain PC

variable {G : Type} [Group G] {d h n : ℕ}

structure Image (p : Frame G n) (d : ℕ) where
  chart : Chart p.core d
  normalized : ∀ x, p.toAxes.A (chart.s x) = 0
  b : Centre p.core
  j : ℕ
  positive : 0 < j
  bound : j ≤ d
  r : Vec d →ₗ[F] Vec j
  l : Vec j →ₗ[F] Vec d
  split : Function.RightInverse l r
  outer : ∀ x y, r x = r y ↔ ∃ a : p.core, a.val ∈ series G 1 ∧
    MulAut.conj a * chart.action x = chart.action y
  signs : ∀ x y, r x = r y → p.toAxes.B (chart.s x) = p.toAxes.B (chart.s y) ∧
    p.toAxes.C (chart.s x) = p.toAxes.C (chart.s y)

namespace Image

variable {p : Frame G n} (m : Image p d)

def act (x : Vec m.j) : MulAut p.core := m.chart.action (m.l x)
def lift (x : Vec m.j) : G := m.chart.s (m.l x)

theorem one : m.act 0 = 1 := by rw [act,map_zero,m.chart.factor.zero]

theorem separated {x y : Vec m.j} (a : p.core) (ha : a.val ∈ series G 1)
    (he : MulAut.conj a * m.act x = m.act y) : x = y := by
  have hh := (m.outer (m.l x) (m.l y)).mpr ⟨a,ha,he⟩
  rw [m.split _,m.split _] at hh
  exact hh

theorem norm (x : Vec d) : ∃ a : p.core, MulAut.conj a * m.chart.action x = m.act (m.r x) := by
  obtain ⟨a,_,he⟩ := (m.outer x (m.l (m.r x))).mp (m.split _).symm
  exact ⟨a,he⟩

theorem action_value (x : Vec m.j) (a : p.core) :
    (m.act x a).val = m.lift x * a.val * (m.lift x)⁻¹ := rfl

theorem conj_mul (x y : Vec m.j) : m.act x * m.act y =
    MulAut.conj (m.chart.f (m.l x) (m.l y)) * m.act (x+y) := by
  ext a
  change m.lift x * (m.lift y * a.val * (m.lift y)⁻¹) * (m.lift x)⁻¹ =
    (m.chart.f (m.l x) (m.l y)).val * (m.lift (x+y) * a.val * (m.lift (x+y))⁻¹) *
    (m.chart.f (m.l x) (m.l y)).val⁻¹
  simp only [lift,Chart.f,map_add]
  group

variable [Finite G]

theorem nonzero : ∃ x, p.toAxes.B (m.lift x) = 1 := by
  obtain ⟨y,hy⟩ := p.marked_B m.chart m.normalized
  exact ⟨m.r y,((m.signs _ _ (m.split _)).1).trans hy⟩

theorem square_test (x : Vec m.j) : ∃ k : p.core,
    k.val ∈ series G 1 ∧ p.toAxes.a k.val = 0 ∧
    p.toAxes.b k.val = p.toAxes.C (m.lift x) * p.toAxes.B (m.lift x) ∧
    m.act x k = k ∧ m.act x ^ 2 = MulAut.conj k := by
  let k : p.core := ⟨m.lift x ^ 2,p.core_le (Binary.sq_mem _)⟩
  refine ⟨k,Binary.sq_mem _,?_,p.toAxes.b_sq _,?_,?_⟩
  · change p.toAxes.a (m.lift x^2) = 0
    rw [p.toAxes.a_sq,lift,m.normalized,mul_zero]
  · apply Subtype.ext
    rw [action_value]
    change m.lift x * m.lift x^2 * (m.lift x)⁻¹ = m.lift x^2
    group
  · ext a
    change m.lift x * (m.lift x * a.val * (m.lift x)⁻¹) * (m.lift x)⁻¹ =
      m.lift x^2 * a.val * (m.lift x^2)⁻¹
    simp only [sq,mul_inv_rev,mul_assoc]

theorem product_test (x y : Vec m.j) : ∃ a : p.core, a.val ∈ series G 1 ∧
    m.act x * m.act y = MulAut.conj a * m.act (x+y) :=
  ⟨_,p.phi_factor m.chart m.normalized _ _,m.conj_mul x y⟩

theorem w_test (x : Vec m.j) : ⁅p.w,m.lift x⁆ ∈ series G 3 := by
  apply bit_zero.mp
  rw [p.toAxes.action_zero p.hw p.aw,lift,m.normalized,mul_zero]

end Image

variable [Finite G]

def Image.Full {p : Frame G (h+5)} (m : Image p d) : Prop :=
  Nonempty (Factor m.act) ∧ ∀ f : Factor m.act,
    (∃ a : Factor.Coeff d, Nonempty (((f.pull m.r.toAddMonoidHom).family m.b a).Model ≃* G)) ∧
    ∀ a : Factor.Coeff d, Shape ((f.pull m.r.toAddMonoidHom).family m.b a).Model (d+1) 2 (h+1)

theorem Shape.reduction (s : Shape G (d+1) 2 (h+1)) :
    ∃ (p : Frame G (h+5)) (m : Image p d), m.Full := by
  obtain ⟨p,c,hs,⟨b⟩,_,_⟩ := s.two
  obtain ⟨j,r,l,hj,hj',hl,hr,ht⟩ := p.rank c hs
  let m : Image p d := ⟨c,hs,b,j,hj,hj',r,l,hl,hr,ht⟩
  exact ⟨p,m,p.image_forms c s b m.act r.toAddMonoidHom l.toAddMonoidHom hl m.one m.norm⟩

theorem Shape.three (s : Shape G (d+1) 2 1) :
    ∃ (p : Frame G 5) (m : Image p d), m.Full ∧ ∃ γ l, (Table.short γ l).Matches p.core := by
  obtain ⟨p,m,hm⟩ := s.reduction
  exact ⟨p,m,hm,p.matches3 s.plane_size⟩

theorem Shape.four (s : Shape G (d+1) 2 2) :
    ∃ (p : Frame G 6) (m : Image p d), m.Full ∧ ∃ κ γ η l, (Table.long κ γ η l).Matches p.core := by
  obtain ⟨p,m,hm⟩ := s.reduction
  exact ⟨p,m,hm,p.matches4 s.plane_size⟩

end Gruppen2048.Flat
