module
public import Gruppen2048.FlatLWord
public import Gruppen2048.FlatLWords

/-! Jeder Schnitt im Kern von A lässt sich durch Elemente aus Φ
auf die acht ausgewählten Konjugationen normieren. -/

@[expose] public section
namespace Gruppen2048.Flat.L

open scoped commutatorElement
open Binary Chain PC
variable {i : I} {G : Type} [Group G] {d : ℕ}

def Runs (j : K i →* G) (g : G) (t : U) : Prop :=
  ∀ a, g * j a = j (act t a) * g

theorem runs_of {j : K i →* G} {g : G} {t : U}
    (hw : g*j w*g⁻¹ = j (act t w)) (hz : g*j z*g⁻¹ = j (act t z)) : Runs j g t := by
  have hh : (MulAut.conj g).toMonoidHom.comp j = j.comp (action i t).toMonoidHom :=
    detect hw hz
  intro a
  exact mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun hh a)

def RawRuns (j : K i →* G) (g : G) (t : T) : Prop :=
  ∀ a, g * j a = j (rawAct t a) * g

theorem raw_of {j : K i →* G} {g : G} {t : T}
    (hw : g*j w*g⁻¹ = j (rawAct t w)) (hz : g*j z*g⁻¹ = j (rawAct t z)) : RawRuns j g t := by
  let f := (MulAut.conj g).toMonoidHom.comp j
  have hw' : f w = j (rawAct t w) := hw
  have hz' : f z = j (rawAct t z) := hz
  have hr : f r = j (rawAct t r) := by
    rw [r_eq,map_commutatorElement,hw',hz',← r_eq,first_acts,commutatorElement_def,
      map_mul,map_mul,map_mul,map_inv,map_inv]
  have hg (k) : f (gen k) = j (rawAct t (gen k)) := by
    unfold gen
    split
    · exact hw'
    split
    · exact hr
    exact hz'
  have he (x : K i) : f x = j (rawAct t x) := by
    induction x using WellFounded.induction (measure (fun a : K i => a.x.val)).wf with
    | h x ih =>
      rcases validRaw i t x with rfl|h
      · rw [act_one,map_one,map_one]
      rcases down_ok i x with rfl|⟨hl,hd⟩
      · rw [act_one,map_one,map_one]
      rw [h,map_mul,← hg,← ih _ hl,← map_mul,hd]
  exact fun a => mul_inv_eq_iff_eq_mul.mp (he a)

private theorem cover [Finite G] {n : ℕ} {H : Subgroup G} {f : Fin n → G}
    (hn : Nat.card H = n) (hf : Function.Injective f) (hm : ∀ a, f a ∈ H) {x : G}
    (hx : x ∈ H) : ∃ a, f a = x := by
  let g : Fin n → H := fun a => ⟨f a,hm a⟩
  have hb : Function.Bijective g := (Nat.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => hf (congrArg Subtype.val h),by rw [Nat.card_fin,hn]⟩
  obtain ⟨a,ha⟩ := hb.2 ⟨x,hx⟩
  exact ⟨a,congrArg Subtype.val ha⟩

namespace Coord
variable {p : Frame G 6} (c : Coord p i) [Finite G]

omit [Finite G] in
theorem phi_mem (a) : c.map (phi a) ∈ series G 1 := by
  rw [phi_eq,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,map_w,map_r,map_z]
  exact mul_mem (mul_mem (pow_mem p.hw _) (pow_mem (series_antitone (by decide : 1 ≤ 2) p.hr) _))
    (pow_mem (Binary.sq_mem p.z) _)

theorem little_mem (a) : c.map (little a) ∈ series G 3 := by
  rw [little_eq,map_mul,map_pow,map_pow,map_pow,map_pow,map_w,map_r]
  exact mul_mem (pow_mem p.hs _) (pow_mem (series_antitone (by decide : 3 ≤ 4) (p.s _ p.hr)) _)

theorem align (he : Nat.card (series G 1) = Nat.card (series G 2) * 4)
    {g : G} (hg : p.toAxes.A g = 0) : ∃ a ∈ series G 1, ∃ t, RawRuns c.map (a*g) t := by
  have hw : ⁅g,p.w⁆ ∈ series G 3 := by
    apply (bit_zero (i := 2)).mp
    rw [bit_swap,p.toAxes.action_zero p.hw p.aw,hg,mul_zero]
  have hs : Nat.card (series G 3) = 8 := p.toTower.size (by decide) (by decide)
  have ht : Nat.card (series G 1) = 64 := by rw [he,p.toTower.size (by decide) (by decide)]; decide
  obtain ⟨x,hx⟩ := cover hs (f := fun a => c.map (little a)) (by
    intro a b h
    apply Fin.ext
    rw [← little_inv i a,← little_inv i b,c.inj h]) c.little_mem hw
  obtain ⟨y,hy⟩ := cover ht (f := fun a => c.map (phi a)) (by
    intro a b h
    apply Fin.ext
    rw [← phi_inv i a,← phi_inv i b,c.inj h]) c.phi_mem (comm_mem g p.z)
  let a : K i := (norm i x y).1
  let t := (norm i x y).2
  obtain ⟨h₁,h₂,k,hk⟩ := validNorm i x y
  refine ⟨(c.map a)⁻¹,inv_mem ?_,t,raw_of ?_ ?_⟩
  · unfold a
    rw [hk]
    exact c.phi_mem _
  · have hh : c.map (little x * w) = c.map (a * rawAct t w * a⁻¹) := congrArg c.map h₁
    rw [map_mul,map_w,hx,commutatorElement_def,map_mul,map_mul,map_inv] at hh
    rw [map_w]
    calc
      _ = (c.map a)⁻¹ * (g*p.w*g⁻¹*p.w⁻¹*p.w) * c.map a := by group
      _ = _ := by rw [hh]; group
  · have hh : c.map (phi y * z) = c.map (a * rawAct t z * a⁻¹) := congrArg c.map h₂
    rw [map_mul,map_z,hy,commutatorElement_def,map_mul,map_mul,map_inv] at hh
    rw [map_z]
    calc
      _ = (c.map a)⁻¹ * (g*p.z*g⁻¹*p.z⁻¹*p.z) * c.map a := by group
      _ = _ := by rw [hh]; group

theorem mark {g : G} {t : T} (ht : t.val < num i) (h : RawRuns c.map g t) (hb : p.toAxes.B g = 1) :
    B i t = true := by
  by_contra! hh
  obtain ⟨j,hj⟩ := B_test i t ht (by simpa using hh)
  have he : ⁅g,p.z^2⁆ = c.map (little j) := by
    rw [← c.map_z,← map_pow,sq,commutatorElement_def,h,mul_inv_cancel_right,← map_inv,← map_mul,hj]
  rw [Axes.B,bit_swap,he,bit_zero.mpr (c.little_mem _)] at hb
  exact zero_ne_one hb

end Coord
end Gruppen2048.Flat.L
