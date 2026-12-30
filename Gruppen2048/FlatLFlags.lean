module
public import Gruppen2048.FlatLIntrinsic
public import Gruppen2048.FlatLSeries

@[expose] public section
namespace Gruppen2048.Flat.L

open scoped commutatorElement
open LayerFacts
variable [hfacts : LayerFacts]
include hfacts
open Binary Chain PC
variable {d n : ℕ}

namespace Data
variable (a : Data d)

theorem mem (hn : 1 ≤ n) (hl : n ≤ 6) {k : K a.i} :
    a.j k ∈ series a.M n ↔ n ≤ dep k := by
  rw [a.series_eq hn hl,a.memD,memH hl]

theorem no (hn : 1 ≤ n) (hl : n ≤ 6) {k : K a.i} :
    a.j k ∉ series a.M n ↔ dep k < n := by rw [a.mem hn hl,not_le]

theorem flagA (g : a.M) :
    ⁅a.j u,g⁆ ∉ series a.M 5 ↔ oddZ g.a = true := by
  rw [a.bracket,a.no (by decide) (by decide)]
  exact (identify _ _ _).1

theorem flagC (g : a.M) (hz : oddZ g.a = true) :
    ⁅a.j r,g⁆ ∉ series a.M 4 ↔ cval a.i (a.t g.v) = false := by
  rw [a.bracket,a.no (by decide) (by decide)]
  exact (identify _ _ _).2 hz

theorem frame {k : K a.i} (hk : primeW k) {g : a.M} (hz : oddZ g.a = true)
    (hc : cval a.i (a.t g.v) = false) : ∃ p : Frame a.M 6, p.w = a.j k ∧ p.z = g := by
  obtain ⟨t⟩ := a.shape.tower
  obtain ⟨hr,hu,_⟩ := raw a.i
  obtain ⟨hw,hc',hr'⟩ := good_w _ _ hk
  let p : Axes a.M :=
    { toStart := t.toStart
      t := a.j r
      u := a.j u
      z := g
      ht := (a.mem (by decide) (by decide)).mpr hr.ge
      nt := (a.no (by decide) (by decide)).mpr (by omega)
      hu := (a.mem (by decide) (by decide)).mpr hu.ge
      nu := (a.no (by decide) (by decide)).mpr (by omega)
      cz := (a.flagC g hz).mpr hc
      az := (a.flagA g).mpr hz }
  let T : Tower a.M 6 := ⟨p,t.long,t.stop,t.line⟩
  have ha : p.a (a.j k) = 0 := by
    change bit 4 ⁅a.j r,a.j k⁆ = 0
    rw [← map_commutatorElement,bit_zero,a.mem (by decide) (by decide)]
    exact hc'
  have hb : p.b (a.j k) = 1 := by
    have hh := p.action_zero ((a.mem (by decide) (by decide)).mpr hw) ha (a.j z)
    have hz' : p.A (a.j z) = 1 := bit_one.mpr ((a.flagA _).mpr (raw _).2.2.2.2)
    rw [hz',mul_one,← map_commutatorElement] at hh
    rw [← hh,bit_one,a.no (by decide) (by decide),hr']
    decide
  exact ⟨⟨T,a.j k,(a.mem (by decide) (by decide)).mpr hw,ha,hb⟩,rfl,rfl⟩

end Data

variable {a b : Data d}

theorem mem_iso (f : b.M ≃* a.M) (x : b.M) (n : ℕ) :
    f x ∈ series a.M n ↔ x ∈ series b.M n := by
  rw [← series_map f.toMonoidHom f.surjective]
  exact ⟨by rintro ⟨z,hz,h⟩; rwa [← f.injective h],fun h => ⟨x,h,rfl⟩⟩

theorem iso_bits (f : b.M ≃* a.M) (x : b.M) :
    bit n (f x) = bit n x := by
  classical
  simp only [bit,mem_iso f x]

theorem flag_transport (f : b.M ≃* a.M) (g : b.M) :
    oddZ (f g).a = oddZ g.a ∧
    (oddZ g.a = true → cval a.i (a.t (f g).v) = cval b.i (b.t g.v)) := by
  obtain ⟨t⟩ := a.shape.tower
  have hc : bit 3 ⁅a.j r,f g⁆ = bit 3 ⁅b.j r,g⁆ := by
    have hh := t.l₂.br t.l₃ ((a.mem (by decide) (by decide)).mpr (raw a.i).1.ge)
      ((a.no (by decide) (by decide)).mpr (by rw [(raw a.i).1]; decide))
      ((mem_iso f (b.j r) _).mpr ((b.mem (by decide) (by decide)).mpr (raw b.i).1.ge)) (f g)
    rw [← map_commutatorElement,iso_bits,iso_bits,bit_one.mpr
      ((b.no (by decide) (by decide)).mpr (by rw [(raw b.i).1]; decide)),one_mul] at hh
    exact hh.symm
  have ha : bit 4 ⁅a.j u,f g⁆ = bit 4 ⁅b.j u,g⁆ := by
    have hh := t.l₃.br t.l₄ ((a.mem (by decide) (by decide)).mpr (raw a.i).2.1.ge)
      ((a.no (by decide) (by decide)).mpr (by rw [(raw a.i).2.1]; decide))
      ((mem_iso f (b.j u) _).mpr ((b.mem (by decide) (by decide)).mpr (raw b.i).2.1.ge)) (f g)
    rw [← map_commutatorElement,iso_bits,iso_bits,bit_one.mpr
      ((b.no (by decide) (by decide)).mpr (by rw [(raw b.i).2.1]; decide)),one_mul] at hh
    exact hh.symm
  have hz : oddZ (f g).a = oddZ g.a := by
    rw [Bool.eq_iff_iff,← a.flagA,← b.flagA,← bit_one,← bit_one,ha]
  refine ⟨hz,fun h => ?_⟩
  have hh : cval a.i (a.t (f g).v) = false ↔ cval b.i (b.t g.v) = false := by
    rw [← a.flagC _ (hz.trans h),← b.flagC _ h,← bit_one,← bit_one,hc]
  exact Bool.eq_iff_iff.mpr (by simpa using not_congr hh)

end Gruppen2048.Flat.L
