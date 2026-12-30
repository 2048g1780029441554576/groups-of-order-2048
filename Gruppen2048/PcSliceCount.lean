module

public import Gruppen2048.PcSliceCert
public import Gruppen2048.PcSliceMass
public import Gruppen2048.PcSliceTable

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary Mark

variable {d n : ℕ} {ms : List (List ℕ)} {p bs : List ℕ} {rs : Code} {i : Fin d}

def Permuted (A : Fin n → Vec d →ₗ[F] Vec d) (i : Fin d) (U : Vec d →ₗ[F] Vec d) : Prop :=
  (∀ x : Vec d, U x i = x i) ∧ ∃ σ : Equiv.Perm (Fin n), ∀ j, (A j).comp U = A (σ j)

theorem Permuted.of_check {cs perm inv : List ℕ}
    (hl : ms.length = n) (hv : ms.all (matrixValid d) = true)
    (hu : cs.length = d) (hc : rightCheck n ms cs perm inv = true)
    (hr : rowCheck d i.val cs = true) :
    Permuted (family d n ms) i (bitMap d cs) :=
  ⟨rowCheck_spec hr, rightCheck_perm hl hv hu hc⟩

theorem Permuted.complete {A : Fin n → Vec d →ₗ[F] Vec d} {U : Vec d →ₗ[F] Vec d}
    {g : List ℕ} (h : Permuted A i U) (hs : Step rs bs g U) :
    ∃ V : Vec d →ₗ[F] Vec d, Step rs bs g V ∧ (∀ x, x i ≠ 0 → V x i ≠ 0) ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ j, (A j).comp V = A (σ j) :=
  ⟨U,hs,fun x hx => (h.1 x).symm ▸ hx,h.2⟩

theorem SliceData.count {gs : Moves}
    (hc : SliceData rs bs i)
    (hp : ∀ a ∈ p ++ [1], 0 < a) (ht : (p ++ [1]).sum = 11) (hpos : 0 < p.length)
    (hr : Ready p growsFast rs) (hm : Marked p rs gs)
    (hl : ms.length = n) (hv : ms.all (matrixValid d) = true)
    (htab : ms.all (rowCheck d i.val) = true)
    (hk : ∀ j, FixesCodes rs bs (family d n ms j))
    (hs : SliceSteps rs bs gs (family d n ms) (fun x => x i ≠ 0)) :
    (ms.map (sliceTerm d i.val)).sum = Nat.card ↥(childSet p rs) * n := by
  obtain ⟨hw,hf⟩ := slice_table i hl hv htab
  have he := slice_mass i hp ht hpos hr hm hc.inj hc.mem hc.covers _ hw hk hs
  rwa [hf,Fintype.card_fin] at he

end Gruppen2048.PC.Plane
