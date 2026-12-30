module
public import Gruppen2048.FlatVRank
public import Gruppen2048.FlatVSigns

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {i : Index} {p : Triple i.N}

theorem Regular.kill (h : Regular p) (u : i.N →* Multiplicative F)
    (hu : ∀ a ∈ i.floor 2, u a = 1) (hr : ∀ a ∈ rows p, u a = 1)
    {a : i.N} (ha : p.inc a ∈ series p.M 1) : u a = 1 := by
  have st {s : Step i.N} (hs : Mild s) (h₁ : s.q ∈ rows p) (h₂ : diff s ∈ rows p) :
      Stamp u 1 s := by
    refine ⟨by rw [hr s.q h₁,one_mul],fun x => ?_⟩
    rw [one_mul,mul_one,u_invariant hs.phi u hu (hr _ h₂)]
  have fit : p.Fits u 1 1 1 :=
    ⟨st h.r (by simp [rows]) (by simp [rows]),st h.s (by simp [rows]) (by simp [rows]),
      st h.t (by simp [rows]) (by simp [rows]),
      by rw [hr _ (by simp [rows]),commutatorElement_one_left],
      by rw [hr _ (by simp [rows]),commutatorElement_one_left],
      by rw [hr _ (by simp [rows]),commutatorElement_one_left]⟩
  have hv : fit.hom (p.inc a) = 1 := char_kills fit.hom ha
  rwa [fit.base] at hv

def mix (k : i.N) := Index.mark k ^^ k.flag

theorem mix_mul (x y : i.N) : mix (x*y) = (mix x ^^ mix y) := by
  rw [mix,Index.mark_mul,Index.flag_mul,mix,mix]
  cases Index.mark x <;> cases Index.mark y <;> cases x.flag <;> cases y.flag <;> rfl

theorem Regular.full (h : Regular p) (hb : p.inc i.b ∈ series p.M 1)
    (hh : p.inc i.H ∈ series p.M 1) : Full p := by
  have hb' : Index.mark i.b = true := by
    have t : ∀ l, (w : K l).x.val.testBit 0 = true := by decide +kernel
    exact t i.old
  have rule (f : i.N → Bool) (ho : f 1 = false) (hm : ∀ a b, f (a*b) = (f a ^^ f b))
      (he : ∀ a ∈ i.floor 2, f a = false) {a : i.N} (ha : p.inc a ∈ series p.M 1)
      (hf : f a = true) : ∃ k ∈ rows p, f k = true := by
    by_contra! h'
    have h₀ := h.kill (bitHom f ho hm) (fun k hk => bits_false.mpr (he k hk))
      (fun k hk => bits_false.mpr (Bool.eq_false_iff.mpr (h' k hk))) ha
    exact Bool.false_ne_true ((bits_false.mp h₀).symm.trans hf)
  refine ⟨rule Index.mark (Index.mark1 i.old) Index.mark_mul
    (fun k hk => (floor_bits k hk).1) hb hb',
    rule Step.M.flag rfl Index.flag_mul (fun k hk => (floor_bits k hk).2) hh rfl,?_⟩
  have he (k : i.N) (hk : k ∈ i.floor 2) : mix k = false := by
    rw [mix,(floor_bits _ hk).1,(floor_bits _ hk).2];rfl
  obtain ⟨k,hk,hk'⟩ := rule mix (by rw [mix,show Index.mark (1 : i.N) = false from Index.mark1 _];rfl)
    mix_mul he hb (by rw [mix,hb'];rfl)
  exact ⟨k,hk,fun h => by rw [mix,h,Bool.xor_self] at hk';contradiction⟩
end Gruppen2048.Flat.V
