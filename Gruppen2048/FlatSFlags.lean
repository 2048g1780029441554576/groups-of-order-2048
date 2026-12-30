module
public import Gruppen2048.FlatSIntrinsic

@[expose] public section
namespace Gruppen2048.Flat.S

open scoped commutatorElement
open Binary Chain PC
variable {d n : ℕ}

namespace Data
variable (a : Data d)

theorem mem (hn : 1 ≤ n) (hl : n ≤ 5) {k : K a.i} :
    a.j k ∈ series a.M n ↔ n ≤ dep k := by
  rw [a.series_eq hn hl,a.memD,memH hl]

theorem no (hn : 1 ≤ n) (hl : n ≤ 5) {k : K a.i} :
    a.j k ∉ series a.M n ↔ dep k < n := by rw [a.mem hn hl,not_le]

theorem bracket (k : K a.i) (g : a.M) :
    ⁅a.j k,g⁆ = a.j (br k g.a (a.t g.v)) := by
  suffices hh : ⁅a.j k,a.j g.a*a.fac.lift g.v⁆ = a.j (br k g.a (a.t g.v)) by
    rwa [a.decode] at hh
  have he : a.fac.lift g.v * (a.j k)⁻¹ = (a.j (act (a.t g.v) k))⁻¹ * a.fac.lift g.v := by
    rw [eq_inv_mul_iff_mul_eq,← mul_assoc,← a.lift_j,mul_inv_cancel_right]
  rw [commutatorElement_def,br,map_mul,map_mul,map_mul,map_inv,map_inv,
    mul_assoc (a.j k) _ (a.j k)⁻¹,mul_assoc (a.j g.a),he]
  group

theorem flagA (g : a.M) :
    ⁅a.j u,g⁆ ∉ series a.M 5 ↔ oddZ g.a = true := by
  have stop := a.shape.size.series_eq_bot (by simp [layers] : (layers (d+1) 2 1).length ≤ 5)
  rw [stop,Subgroup.mem_bot,a.bracket,← map_one a.j,a.j_inj.eq_iff]
  exact (identify _ _ _).1

theorem flagC (g : a.M) (hz : oddZ g.a = true) :
    ⁅a.j r,g⁆ ∉ series a.M 4 ↔ C (a.t g.v) = false := by
  rw [a.bracket,a.no (by decide) (by decide)]
  exact (identify _ _ _).2 hz

theorem frame {k : K a.i} (hk : primeW k) {g : a.M} (hz : oddZ g.a = true)
    (hc : C (a.t g.v) = false) : ∃ p : Frame a.M 5, p.w = a.j k ∧ p.z = g := by
  obtain ⟨t⟩ := a.shape.tower
  obtain ⟨hr,hu,_⟩ := raw a.i
  obtain ⟨hw,hc',_,hr'⟩ := good_w _ _ hk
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
  let T : Tower a.M 5 := ⟨p,t.long,t.stop,t.line⟩
  have ha : p.a (a.j k) = 0 := by
    change bit 4 ⁅a.j r,a.j k⁆ = 0
    rw [← map_commutatorElement,hc',map_one,bit_identity]
  have hb : p.b (a.j k) = 1 := by
    change bit 2 ⁅a.j k,g⁆ = 1
    rw [a.bracket,bit_one,a.no (by decide) (by decide),hr' _ hz _ hc]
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
    (oddZ g.a = true → C (a.t (f g).v) = C (b.t g.v)) := by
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
  have hh : C (a.t (f g).v) = false ↔ C (b.t g.v) = false := by
    rw [← a.flagC _ (hz.trans h),← b.flagC _ h,← bit_one,← bit_one,hc]
  exact Bool.eq_iff_iff.mpr (by simpa using not_congr hh)

end Gruppen2048.Flat.S
