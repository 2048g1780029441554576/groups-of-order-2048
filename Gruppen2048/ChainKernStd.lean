module

public import Gruppen2048.ChainTwoCode
public import Gruppen2048.FlatPlane

/-! # Standardform von Q = G/P₃ im Fall II

Q hat Schichten d, e, 1. Auf Q gibt es Charaktere A, B, C und auf Φ(Q) Linearformen a, b, k, so dass k das Komplement
zu ⟨t⟩ festlegt: [w,x] = t^(a(w)B(x)+b(w)A(x)), a(x²) = CA, b(x²) = CB, und k(x²) = 0 auf ker A ∩ ker B.
Die Form k entsteht als v-Koordinate von [w,z²]. -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat

open scoped commutatorElement

/-- Die Struktur von Q samt dem ausgezeichneten Charakter A. -/
structure Std (Q : Type) [Group Q] (A : Q → F) where
  t : Q
  z : Q
  B : Q → F
  C : Q → F
  a : Q → F
  b : Q → F
  k : Q → F
  t_mem : t ∈ series Q 2
  t_all : ∀ x ∈ series Q 2, x = 1 ∨ x = t
  t_comm : ∀ x, x * t = t * x
  A_mul : ∀ x y, A (x*y) = A x + A y
  B_mul : ∀ x y, B (x*y) = B x + B y
  C_mul : ∀ x y, C (x*y) = C x + C y
  a_mul : ∀ x ∈ series Q 1, ∀ y ∈ series Q 1, a (x*y) = a x + a y
  b_mul : ∀ x ∈ series Q 1, ∀ y ∈ series Q 1, b (x*y) = b x + b y
  k_mul : ∀ x ∈ series Q 1, ∀ y ∈ series Q 1, k (x*y) = k x + k y
  A_z : A z = 1
  B_z : B z = 0
  C_z : C z = 1
  a_t : a t = 0
  b_t : b t = 0
  k_t : k t = 1
  a_sq : ∀ x, a (x^2) = C x * A x
  b_sq : ∀ x, b (x^2) = C x * B x
  k_sq : ∀ x, A x = 0 → B x = 0 → k (x^2) = 0
  sq_one : ∀ w ∈ series Q 1, w^2 = 1
  comm : ∀ w ∈ series Q 1, ∀ x ∈ series Q 1, w*x = x*w
  act : ∀ w ∈ series Q 1, ∀ x, ⁅w,x⁆ = if a w * B x + b w * A x = 0 then 1 else t
  B_out : ∃ x, A x = 0 ∧ B x = 1

variable {Q G : Type} [Group Q] [Group G] {a : Base Q}

namespace Base.Projection

variable (b : a.Projection G)

open Classical in
/-- Die zweite Koordinate im Kern. -/
noncomputable def low (y : G) : F := if h : ∃ i j, y = b.z i j then h.choose_spec.choose else 0

theorem low_z (i j) : b.low (b.z i j) = j := by
  have h : ∃ i' j', b.z i j = b.z i' j' := ⟨i,j,rfl⟩
  rw [low,dif_pos h]
  exact (b.inj h.choose_spec.choose_spec).2.symm

theorem low_mul {x y : G} (hx : b.p x = 1) (hy : b.p y = 1) : b.low (x*y) = b.low x + b.low y := by
  obtain ⟨i,j,rfl⟩ := b.cover x hx
  obtain ⟨u,v,rfl⟩ := b.cover y hy
  rw [b.add,b.low_z,b.low_z,b.low_z]

theorem std [Finite G] (hf : b.Fits 3) (s : Start G) (h5 : series G 5 = ⊥) (hq : series Q 3 = ⊥) :
    Nonempty (Std Q a.c) := by
  have ker (x : G) : b.p x = 1 ↔ x ∈ series G 3 := by rw [← hf.ker']; exact Iff.rfl
  obtain ⟨p0⟩ := s.axes
  -- die Achse u durch z 1 0 ersetzen
  have hu0 : b.z 1 0 ∈ series G 3 := (ker _).mp (b.ker _ _)
  have Aeq (x : G) (u : G) (hu : u ∈ series G 3) (nu : u ∉ series G 4) : bit 4 ⁅u,x⁆ = a.c (b.p x) := by
    obtain ⟨i,j,rfl⟩ := b.cover u ((ker u).mpr hu)
    have hi : i = 1 := (scalar_cases i).resolve_left (by rintro rfl; exact nu (hf.tail j))
    subst hi
    rw [← commutatorElement_inv,bit_inv,b.tail_comm,mul_one]
    rcases scalar_cases (a.c (b.p x)) with h | h
    · rw [h,b.identity,bit_identity]
    · rw [h]; refine bit_one.mpr ?_
      rw [h5,Subgroup.mem_bot]; intro e; exact one_ne_zero (b.inj (e.trans b.identity.symm)).2
  have hA (x : G) : p0.A x = a.c (b.p x) := Aeq x p0.u p0.hu p0.nu
  let z2 := p0.z^2
  have hz2 : z2 ∈ series G 1 := pow_mem_series p0.z 1
  let K (w : G) : F := b.low ⁅w,z2⁆
  have still (w : G) (hw : w ∈ series G 1) : a.c (b.p w) = 0 := by
    refine a.series_zero le_rfl ?_
    rw [← series_map b.p b.surj]; exact Subgroup.mem_map_of_mem _ hw
  have in3 (w : G) (hw : w ∈ series G 1) (x : G) (hx : x ∈ series G 1) : b.p ⁅w,x⁆ = 1 := (ker _).mpr (br_first hw hx)
  have K_mul (w : G) (hw : w ∈ series G 1) (x : G) (hx : x ∈ series G 1) : K (w*x) = K w + K x := by
    obtain ⟨i,j,h⟩ := b.cover _ (in3 x hx z2 hz2)
    have e : ⁅w*x,z2⁆ = ⁅x,z2⁆ * ⁅w,z2⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul,h,b.still (still w hw),mul_inv_cancel_right]
    change b.low _ = b.low _ + b.low _
    rw [e,b.low_mul (in3 x hx _ hz2) (in3 w hw _ hz2),add_comm]
  have K_ker (w : G) (hw : w ∈ series G 3) : K w = 0 := by
    obtain ⟨i,j,rfl⟩ := b.cover w ((ker w).mpr hw)
    change b.low _ = 0
    rw [← commutatorElement_inv,b.tail_comm,still _ hz2,zero_mul,b.identity,inv_one,← b.identity,b.low_z]
  have K_t : K p0.t = 1 := by
    have h1 : ⁅p0.t,z2⁆ ∈ series G 4 := br_first p0.ht hz2
    have h2 : ⁅p0.t,z2⁆ ∉ series G 5 := bit_one.mp p0.a_z
    obtain ⟨i,j,h⟩ := b.cover _ ((ker _).mpr (series_antitone (by decide) h1))
    have hi : i = 0 := (scalar_cases i).resolve_right (by rintro rfl; rw [h] at h1; exact hf.top _ h1)
    have hj : j = 1 := (scalar_cases j).resolve_left (by
      rintro rfl; rw [h,hi,b.identity] at h2; exact h2 (one_mem _))
    change b.low _ = 1
    rw [h,b.low_z,hj]
  have K_sq (x : G) (h1 : a.c (b.p x) = 0) (h2 : p0.B x = 0) : K (x^2) = 0 := by
    have h3 : ⁅x,z2⁆ ∈ series G 3 := by
      rw [← commutatorElement_inv]; exact inv_mem (bit_zero.mp h2)
    obtain ⟨i,j,h⟩ := b.cover _ ((ker _).mpr h3)
    have e : ⁅x^2,z2⁆ = ⁅x,z2⁆ * ⁅x,z2⁆ := by
      rw [sq,commutatorElement_mul_left_eq_conj_mul,h,b.still h1,mul_inv_cancel_right]
    change b.low _ = 0
    rw [e,h,b.add,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,b.low_z]
  -- Abstieg
  have hm {i} {x : G} (hx : x ∈ series G i) : b.p x ∈ series Q i := by
    rw [← series_map b.p b.surj]; exact Subgroup.mem_map_of_mem _ hx
  have up {i} {x : Q} (hx : x ∈ series Q i) : ∃ y ∈ series G i, b.p y = x := by
    rw [← series_map b.p b.surj] at hx; exact Subgroup.mem_map.mp hx
  have h31 : series G 3 ≤ series G 1 := series_antitone (by decide)
  have mem {i} (hi : i ≤ 3) {x : G} : b.p x ∈ series Q i ↔ x ∈ series G i := by
    refine ⟨fun h => ?_,hm⟩
    obtain ⟨y,hy,e⟩ := up h
    have : y⁻¹*x ∈ series G 3 := (ker _).mp (by rw [map_mul,map_inv,e,inv_mul_cancel])
    have h := mul_mem hy (series_antitone hi this)
    rwa [mul_inv_cancel_left] at h
  choose f hf0 using b.surj
  have fib (x : G) : (f (b.p x))⁻¹ * x ∈ series G 3 := (ker _).mp (by rw [map_mul,map_inv,hf0,inv_mul_cancel])
  have inv1 (g : G → F) (hg : ∀ x y, g (x*y) = g x + g y) (h3 : ∀ x ∈ series G 3, g x = 0) (x : G) :
      g (f (b.p x)) = g x := by
    have := hg (f (b.p x)) ((f (b.p x))⁻¹ * x)
    rw [mul_inv_cancel_left,h3 _ (fib x),add_zero] at this
    exact this.symm
  have inv2 (g : G → F) (hg : ∀ x ∈ series G 1, ∀ y ∈ series G 1, g (x*y) = g x + g y) (h3 : ∀ x ∈ series G 3, g x = 0)
      (x : G) (hx : x ∈ series G 1) : g (f (b.p x)) = g x := by
    have hfx : f (b.p x) ∈ series G 1 := (mem (by decide)).mp (by rw [hf0]; exact hm hx)
    have := hg (f (b.p x)) hfx ((f (b.p x))⁻¹ * x) (h31 (fib x))
    rw [mul_inv_cancel_left,h3 _ (fib x),add_zero] at this
    exact this.symm
  have hB := inv1 p0.B p0.B_mul (fun x hx => bit_zero.mpr (by
    rw [← commutatorElement_inv]
    exact inv_mem (series_antitone (by decide : 3 ≤ 4) (br_mem hx _))))
  have hC := inv1 p0.C p0.C_mul (fun x hx => bit_zero.mpr (series_antitone (by decide : 4 ≤ 5) (br_second p0.ht (series_antitone (by decide) hx))))
  have h32 : series G 3 ≤ series G 2 := series_antitone (by decide)
  have ha := inv2 p0.a (fun x hx y hy => p0.a_mul hx hy) (fun x hx => p0.a_zero (h32 hx))
  have hb := inv2 p0.b (fun x hx y hy => p0.b_mul hx hy) (fun x hx => p0.b_zero (h32 hx))
  have hk := inv2 K K_mul K_ker
  have p1 (x : G) : x^2 ∈ series G 1 := pow_mem_series x 1
  have t21 : series G 2 ≤ series G 1 := series_antitone (by decide)
  refine ⟨{
    t := b.p p0.t, z := b.p p0.z, B := fun x => p0.B (f x), C := fun x => p0.C (f x)
    a := fun x => p0.a (f x), b := fun x => p0.b (f x), k := fun x => K (f x)
    t_mem := hm p0.ht, t_all := ?_, t_comm := ?_, A_mul := a.mul, B_mul := ?_, C_mul := ?_
    a_mul := ?_, b_mul := ?_, k_mul := ?_, A_z := ?_, B_z := ?_, C_z := ?_, a_t := ?_, b_t := ?_, k_t := ?_
    a_sq := ?_, b_sq := ?_, k_sq := ?_, sq_one := ?_, comm := ?_, act := ?_, B_out := ?_ }⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := up hx
    rcases bit_of_ne p0.nt p0.l₂ p0.ht hy with h | h
    · exact Or.inl ((ker _).mpr h)
    · refine Or.inr ?_
      have := (ker _).mpr h
      rw [map_mul,map_inv,inv_mul_eq_one] at this; exact this.symm
  · intro x
    have := br_mem (hm p0.ht) x
    rw [hq,Subgroup.mem_bot,commutatorElement_eq_one_iff_mul_comm] at this
    exact this.symm
  · intro x y
    obtain ⟨x,rfl⟩ := b.surj x; obtain ⟨y,rfl⟩ := b.surj y
    rw [← map_mul]; simp only [hB]; exact p0.B_mul x y
  · intro x y
    obtain ⟨x,rfl⟩ := b.surj x; obtain ⟨y,rfl⟩ := b.surj y
    rw [← map_mul]; simp only [hC]; exact p0.C_mul x y
  · intro x hx y hy
    obtain ⟨x,hx',rfl⟩ := up hx; obtain ⟨y,hy',rfl⟩ := up hy
    rw [← map_mul]; simp only [ha _ (mul_mem hx' hy'),ha _ hx',ha _ hy']; exact p0.a_mul hx' hy'
  · intro x hx y hy
    obtain ⟨x,hx',rfl⟩ := up hx; obtain ⟨y,hy',rfl⟩ := up hy
    rw [← map_mul]; simp only [hb _ (mul_mem hx' hy'),hb _ hx',hb _ hy']; exact p0.b_mul hx' hy'
  · intro x hx y hy
    obtain ⟨x,hx',rfl⟩ := up hx; obtain ⟨y,hy',rfl⟩ := up hy
    rw [← map_mul]; simp only [hk _ (mul_mem hx' hy'),hk _ hx',hk _ hy']; exact K_mul x hx' y hy'
  · rw [← hA]; exact p0.A_z
  · exact (hB _).trans p0.B_z
  · exact (hC _).trans p0.C_z
  · exact (ha _ (t21 p0.ht)).trans (p0.a_zero p0.ht)
  · exact (hb _ (t21 p0.ht)).trans (p0.b_zero p0.ht)
  · exact (hk _ (t21 p0.ht)).trans K_t
  · intro x
    obtain ⟨x,rfl⟩ := b.surj x
    rw [← map_pow]; simp only [ha _ (p1 x),hC,← hA]; exact p0.a_sq x
  · intro x
    obtain ⟨x,rfl⟩ := b.surj x
    rw [← map_pow]; simp only [hb _ (p1 x),hC,hB]; exact p0.b_sq x
  · intro x h1 h2
    obtain ⟨x,rfl⟩ := b.surj x
    simp only [hB] at h2
    rw [← map_pow]; simp only [hk _ (p1 x)]; exact K_sq x h1 h2
  · intro w hw
    obtain ⟨w,hw',rfl⟩ := up hw
    rw [← map_pow]; exact (ker _).mpr (s.s.first s.l₂ s.l₃ _ hw')
  · intro w hw x hx
    obtain ⟨w,hw',rfl⟩ := up hw; obtain ⟨x,hx',rfl⟩ := up hx
    have := in3 w hw' x hx'
    rwa [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at this
  · intro w hw x
    obtain ⟨w,hw',rfl⟩ := up hw; obtain ⟨x,rfl⟩ := b.surj x
    have h1 := p0.action hw' x
    simp only [ha _ hw',hb _ hw',hB,← hA,← h1]
    rw [← map_commutatorElement]
    have h2 : ⁅w,x⁆ ∈ series G 2 := br_mem hw' x
    split
    · rename_i h; exact (ker _).mpr (bit_zero.mp h)
    · rename_i h
      rcases bit_of_ne p0.nt p0.l₂ p0.ht h2 with h' | h'
      · exact absurd (bit_zero.mpr h') h
      · have := (ker _).mpr h'
        rw [map_mul,map_inv,inv_mul_eq_one] at this; exact this.symm
  · obtain ⟨x,h1,h2⟩ := p0.independent
    exact ⟨b.p x,by rw [← hA]; exact h1,(hB _).trans h2⟩

end Base.Projection

theorem Code.std {d e : ℕ} (y : Code d e 1) : Nonempty (Std y.Q y.a.c) := by
  obtain ⟨s,hf⟩ := y.shape_fits le_rfl
  refine y.recipe.projection.std hf ⟨s.skip,?_,?_,?_⟩ ?_ ?_
  · exact layer_line s.size (by decide) (by decide)
  · exact layer_line s.size (by decide) (by decide)
  · exact layer_line s.size (by decide) (by decide)
  · exact s.size.series_eq_bot (by simp)
  · exact y.shape.series_eq_bot (by simp)

end Gruppen2048.Chain.Two
