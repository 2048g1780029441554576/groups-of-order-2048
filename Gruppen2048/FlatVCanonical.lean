module
public import Gruppen2048.FlatVChoose

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {i : Index} {G : Type} [Group G]

theorem reduced_iff [Finite G] : Shape G 4 3 2 ↔
    ∃ (i : Index) (t : Triple i.N), Reduced t ∧ Nonempty (t.M ≃* G) := by
  constructor
  · intro hg
    obtain ⟨p,d,i,c,a,hc,ha⟩ := coordinates hg
    obtain ⟨x,hx,ux⟩ := c.choose hg a hc ha (axes 0)
    obtain ⟨y,hy,uy⟩ := c.choose hg a hc ha (axes 1)
    obtain ⟨z,hz,uz⟩ := c.choose hg a hc ha (axes 2)
    obtain ⟨t,ht⟩ := triple_of c.j c.inj (by rw [hc];exact p.core_le) x y z
    have hs := fit_surj ht a.proj (hc.trans a.ker.symm) hx hy hz
    have hv := necessary hg c.inj (by rw [c.jb];exact p.hw) (by rw [c.jH];exact d.mem) ht hs
    have he : Nat.card t.M = Nat.card G := by
      have hh := hg.size 0
      rw [series_zero,Subgroup.card_top] at hh
      rw [t.card,i.size,hh];rfl
    exact ⟨i,t,⟨hv,ux _ ht.one,uy _ ht.two,uz _ ht.three⟩,⟨MulEquiv.ofBijective ht.hom
      ((Nat.bijective_iff_surjective_and_card _).mpr ⟨hs,he⟩)⟩⟩
  rintro ⟨i,t,h,⟨e⟩⟩
  exact h.shape.iso e

theorem num_lt (k : i.N) : num k < 256 := by
  unfold num
  have := k.low.x.isLt
  split <;> omega

theorem num_inj : Function.Injective (num (i:=i)) := by
  rintro ⟨⟨x⟩,a⟩ ⟨⟨y⟩,b⟩ he
  change x.val + (if a then 128 else 0) = y.val + (if b then 128 else 0) at he
  have hx := x.isLt
  have hy := y.isLt
  cases a <;> cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at he <;>
    first | omega | (have : x = y := Fin.ext (by omega);rw [this])

theorem Least.agree {a b : i.N →* i.N} (ha : Least a) (hb : Least b)
    {k : i.N} (hk : k ∈ i.phi) (he : b = shifted a k) : weight a = weight b := by
  have hu : a = shifted b k⁻¹ := by
    rw [he,shift_shift,inv_mul_cancel];ext x;simp [shift_apply]
  exact le_antisymm (by rw [he];exact ha.small k hk (he ▸ hb.neat))
    (by rw [hu];exact hb.small k⁻¹ (inv_mem hk) (hu ▸ ha.neat))

theorem Step.onto (s : Step i.N) : Function.Surjective s.α := by
  have hv : Function.Injective s.α := by
    intro x y he
    have h := s.cross x
    rw [he,s.cross] at h
    exact (mul_left_cancel h).symm
  have h : Finite i.N := Nat.finite_of_card_ne_zero (by rw [i.size];decide)
  exact Finite.surjective_of_injective hv

theorem central_test : ∀ l c, ∀ k : K l,
    k*z = z*k → k*tau c w = w*k → (c = false ∧ (k = 1 ∨ k = v)) := by
  decide +kernel

theorem center {k : i.N} (h : ∀ y, k*y = y*k) :
    (k.low = 1 ∨ k.low = v) ∧ (k.flag && i.rho) = false := by
  obtain ⟨x,s⟩ := k
  have hc (y : K i.old) : x * tau (s && i.rho) y = y*x := by
    have he := congrArg Step.M.low (h (i.step.inc y))
    change x * i.step.turn s y * i.step.carry s false = y*x*1 at he
    simpa [Index.turn_value,Step.carry] using he
  have hz : x*z = z*x := by simpa only [(tau_terms _ _).2.2.1] using hc z
  exact (central_test _ _ _ hz (hc w)).symm
end Gruppen2048.Flat.V
