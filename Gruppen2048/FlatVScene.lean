module
public import Gruppen2048.FlatVCanonical

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {i : Index} {p : Triple i.N}

instance finiteM {i : Index} {p : Triple i.N} : Finite p.M :=
  Nat.finite_of_card_ne_zero (by rw [p.card,i.size];decide)

def J (p : Triple i.N) := p.inc.comp i.step.inc

theorem Valid.mem (h : Valid p) {n : ℕ} (hn : 2 ≤ n) (hl : n ≤ 6) {k : K i.old} :
    J p k ∈ series p.M n ↔ n ≤ dep k := by
  rw [← Index.floor_mem (i:=i) hl]
  exact image_mem p.inj (h.level _ hn hl).symm

theorem Valid.no (h : Valid p) {n : ℕ} (hn : 2 ≤ n) (hl : n ≤ 6) {k : K i.old} :
    J p k ∉ series p.M n ↔ dep k < n := by rw [h.mem hn hl,not_le]

theorem Valid.one (h : Valid p) {k : i.N} :
    p.inc k ∈ series p.M 1 ↔ k ∈ i.phi := image_mem p.inj h.first_eq.symm

theorem table_depth : ∀ l, dep (r : K l) = 2 ∧ dep (u : K l) = 3 ∧
    dep ⁅(r : K l),(z : K l)⁆ = 3 ∧ dep ⁅(u : K l),(z : K l)⁆ = 4 ∧ 5 ≤ dep ⁅(r : K l),(w : K l)⁆ ∧
    tau true (r : K l) = r ∧ tau false (r : K l) = r := by decide +kernel

theorem Valid.scene (h : Valid p) : ∃ (f : Frame p.M 6) (d : Rad f),
    Nonempty (Entry f d i) ∧ f.w = p.inc i.b ∧ f.z = p.inc i.Z ∧ d.h = p.inc i.H ∧
    f.toAxes.t = J p r ∧ f.toAxes.u = J p u := by
  obtain ⟨t⟩ := h.shape.tower
  obtain ⟨hr,hu,hc,ha,hw,ht,hf⟩ := table_depth i.old
  let a : Axes p.M := {
    toStart := t.toStart
    t := J p r
    u := J p u
    z := J p z
    ht := (h.mem (by decide) (by decide)).mpr hr.ge
    nt := (h.no (by decide) (by decide)).mpr (by omega)
    hu := (h.mem (by decide) (by decide)).mpr hu.ge
    nu := (h.no (by decide) (by decide)).mpr (by omega)
    cz := by rw [← map_commutatorElement,h.no (by decide) (by decide)];omega
    az := by rw [← map_commutatorElement,h.no (by decide) (by decide)];omega }
  let T : Tower p.M 6 := ⟨a,t.long,t.stop,t.line⟩
  have ha₁ : a.a (J p w) = 0 := by
    change bit 4 ⁅J p r,J p w⁆ = 0
    rw [← map_commutatorElement,bit_zero,h.mem (by decide) (by decide)]
    exact hw
  have hb₁ : a.b (J p w) = 1 := by
    change bit 2 ⁅J p w,J p z⁆ = 1
    rw [← map_commutatorElement,← r_eq,bit_one,h.no (by decide) (by decide),hr];decide
  let f : Frame p.M 6 := ⟨T,J p w,(h.reached p.own).1,ha₁,hb₁⟩
  have ht' : i.step.α r = r := by
    change tau i.rho (r : K i.old) = _
    cases i.rho;exact hf;exact ht
  have hh (k : K i.old) (hk : i.step.α k = k) : Commute (p.inc i.H) (J p k) := by
    change p.inc i.step.top * p.inc (i.step.inc k) = p.inc (i.step.inc k) * p.inc i.step.top
    rw [← map_mul,i.step.push,hk,map_mul]
  have hnon : p.inc i.H ∉ series p.M 2 := by
    rw [image_mem p.inj (h.level 2 (by decide) (by decide)).symm]
    rintro ⟨x,_,hx⟩
    exact Bool.false_ne_true (congrArg Step.M.flag hx)
  have hh₁ : f.toAxes.a (p.inc i.H) = 0 := by
    change bit 4 ⁅J p r,p.inc i.H⁆ = 0
    rw [(hh _ ht').symm.commutator_eq,bit_identity]
  let d : Rad f := ⟨p.inc i.H,(h.reached p.own).2,hnon,hh₁,hh z (tau_terms _ _).2.2.1⟩
  exact ⟨f,d,⟨⟨p.inc,p.inj,rfl,rfl,rfl⟩⟩,rfl,rfl,rfl,rfl,rfl⟩
end Gruppen2048.Flat.V
