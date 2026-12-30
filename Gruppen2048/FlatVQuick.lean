module
public import Gruppen2048.FlatVQuiet
public import Gruppen2048.FlatVMinimal

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {s : Step i.N}

def above (k : i.N) (n : ℕ) := k.flag = false ∧ n ≤ dep k.low
instance (k : i.N) (n : ℕ) : Decidable (above k n) := by unfold above;infer_instance

theorem above.mem {k : i.N} {n} (h : above k n) (hn : n ≤ 6) : k ∈ i.floor n := by
  obtain ⟨x,e⟩ := k
  obtain ⟨rfl,hx⟩ := (show e = false ∧ n ≤ dep x from h)
  exact (Index.floor_mem hn).mpr hx

def Quick (u : Images i.N) : Prop :=
  Index.neat u.Z.low ∧ Index.odd u.Z = Index.odd i.Z ∧ Index.odd u.B = Index.odd i.b ∧
  Index.odd u.H = Index.odd i.H ∧ above (u.B*i.b⁻¹) 3 ∧ above (u.H*i.H⁻¹) 4 ∧
  above (u.Z^2*(i.Z^2)⁻¹) 2 ∧ above (u.T*i.t⁻¹) 3 ∧
  above (u.B^2*(i.b^2)⁻¹) 4 ∧ above (u.B^4*(i.b^4)⁻¹) 6 ∧ above (u.T^2*(i.t^2)⁻¹) 5

instance (u : Images i.N) : Decidable (Quick u) := by unfold Quick;infer_instance

theorem odd_on_three {f : i.N →* i.N} (hb : Index.odd (f i.b) = Index.odd i.b)
    (hz : Index.odd (f i.Z) = Index.odd i.Z) (hh : Index.odd (f i.H) = Index.odd i.H)
    (x : i.N) : Index.odd (f x) = Index.odd x := by
  let u := bitHom (Index.odd (i:=i)) (o1 i.old) Index.odd_mulN
  have he {a b : i.N} (ha : Index.odd a = Index.odd b) : u a = u b :=
    congrArg (fun k => Multiplicative.ofAdd (fi k)) ha
  have hf : u.comp f = u := Images.determine (he hb) (he hz) (he hh)
  have ht := DFunLike.congr_fun hf x
  change Multiplicative.ofAdd (fi (Index.odd (f x))) =
    Multiplicative.ofAdd (fi (Index.odd x)) at ht
  revert ht
  generalize Index.odd (f x) = a
  generalize Index.odd x = b
  cases a <;> cases b <;> decide +kernel

theorem Quick.result (h : Quick (view s.α)) (v : validFace i (view s.α)) : Mild s ∧ Normalized s.α := by
  obtain ⟨hn,hz,hb,hh,hB,hH,hZ,hT,h2,h4,ht2⟩ := h
  have b : Same s.α 3 i.b := hB.mem (by decide)
  have e : Same s.α 4 i.H := hH.mem (by decide)
  have z : Same s.α 2 (i.Z^2) := by rw [Same,map_pow];exact hZ.mem (by decide)
  rw [Images.view_T] at hT ht2
  have r : Same s.α 3 i.t := hT.mem (by decide)
  have b2 : Same s.α 4 (i.b^2) := by rw [Same,map_pow];exact h2.mem (by decide)
  have b4 : Same s.α 6 (i.b^4) := by rw [Same,map_pow];exact h4.mem (by decide)
  have r2 : Same s.α 5 (i.t^2) := by rw [Same,map_pow];exact ht2.mem (by decide)
  have hm : Mild s := by
    refine ⟨odd_on_three hb hz hh,quiet_first (b.down (by decide) (by decide) (by decide))
      (e.down (by decide) (by decide) (by decide)) z (r.down (by decide) (by decide) (by decide)),?_⟩
    intro n ha hd
    apply quiet_deep ha hd
    · interval_cases n
      · exact b2.down (by decide) (by decide) (by decide)
      · exact b2
      · exact b4.down (by decide) (by decide) (by decide)
      exact b4
    interval_cases n
    · exact r
    · exact r2.down (by decide) (by decide) (by decide)
    · exact r2
    exact Same.one _ _
  exact ⟨hm,s.minimal hm hn v,b,e⟩
end Gruppen2048.Flat.V
