module
public import Gruppen2048.ShortNextCoordGroup

/-! Eine geprüfte Bitmaske ist eine notwendige Bedingung für die
Existenz einer Gruppe über dem vorgelegten Achtercode. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextForms
open Ext PC LastPair ThirdSingle Chain

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {G Q : Type} [Group G] [Group Q] {xs : List Q}
variable {rs : Code} {w : Choice} {d : Table} {live : ℕ} {l : List Cert} {cs : List ℕ}

theorem live_parameter [Finite G] (h : Five G) (h3 : Nat.card (series G 3) = 8)
    (h4 : Nat.card (series G 4) = 2) (j : Q ≃* G ⧸ series G 3)
    (hp : PC.Presents rs xs) (hb : Bounded rs) (hn : rs.length = 8)
    (hc : (relators rs xs).length = 36) (h1 : series Q 1 = lastGens xs 3)
    (B : ShortNextRank.Base xs (last xs cs))
    (hv : valid rs switches cs w d = true) (ha : audit d live 128 1 l) :
    ∃ (A : Type) (_ : AddCommGroup A) (φ : Q →* AddAut A) (μ ν : A →+ ZMod 2)
      (f : cocycles φ) (M : Model φ μ ν) (i : ℕ), 1 ≤ i ∧ i < 128 ∧ live.testBit i = true ∧
        Nonempty (Data (M.op xs) μ ν i) ∧ series (Ext f) 3 = (Ext.proj f).ker ∧
        Nonempty (Ext f ≃* G) := by
  obtain ⟨A,I,φ,μ,ν,f,⟨M⟩,he,e⟩ := over_quotient h h3 h4 j
  have hl := (Relations.length hp.rels).trans hn
  obtain ⟨i,hi,hu,⟨D⟩⟩ := M.parameters h1 hl B.top
  have F : Sym.Frame (M.op xs) φ rs xs switches 36 :=
    ⟨hb,hp,hn.symm,M.flags h1,by decide +kernel,hc⟩
  exact ⟨A,I,φ,μ,ν,f,M,i,hi,hu,restrict hv ha D F B M.T hi hu f he,⟨D⟩,he,e⟩

theorem excluded [Finite G] (h : Five G) (h3 : Nat.card (series G 3) = 8)
    (h4 : Nat.card (series G 4) = 2) (hp : PC.Presents rs xs) (hb : Bounded rs)
    (hn : rs.length = 8) (hc : (relators rs xs).length = 36)
    (h1 : series Q 1 = lastGens xs 3) (B : ShortNextRank.Base xs (last xs cs))
    (hv : valid rs switches cs w d = true) (ha : audit d 0 128 1 l) :
    ¬Nonempty (Q ≃* G ⧸ series G 3) := by
  rintro ⟨j⟩
  obtain ⟨_,_,_,_,_,_,_,i,_,_,hz,_⟩ := live_parameter h h3 h4 j hp hb hn hc h1 B hv ha
  simp at hz

#print axioms live_parameter
#print axioms excluded
end Gruppen2048.Fifth.ShortNextForms
