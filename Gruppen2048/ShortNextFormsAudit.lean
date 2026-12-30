module
public import Gruppen2048.ShortNextFormsRule

set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextForms
open Ext LastPair ThirdSingle Chain

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

structure Cert where
  why : Reason
  hints : List LineHint

def small (r : Reason) (l : List ℕ) : Cert :=
  ⟨r,l.map fun k => (false,(k &&& 127,k >>> 7),(0,0))⟩

def audit (d : Table) (live stop : ℕ) : ℕ → List Cert → Bool
  | start, [] => decide (stop ≤ start)
  | start, c :: cs =>
    (live.testBit start || Reject d start c.why c.hints) && audit d live stop (start+1) cs

theorem audit_mem {d : Table} {live stop start i : ℕ} {l : List Cert}
    (h : audit d live stop start l) (hl : start ≤ i) (hr : i < stop)
    (hz : live.testBit i = false) : ∃ r hs, Reject d i r hs = true := by
  induction l generalizing start with
  | nil =>
    simp [audit] at h
    omega
  | cons c cs ih =>
    rw [audit,Bool.and_eq_true] at h
    by_cases he : start = i
    · subst start
      exact ⟨c.why,c.hints,by simpa [hz] using h.1⟩
    exact ih h.2 (by omega)

theorem restrict {A Q : Type} [AddCommGroup A] [Group Q] {φ : Q →* AddAut A}
    {O : Sym.Op A} {μ ν : A →+ ZMod 2} {i J : ℕ}
    {rs : PC.Code} {xs : List Q} {gs cs : List ℕ} {w : Choice} {d : Table}
    {live stop start : ℕ} {l : List Cert}
    (hv : valid rs gs cs w d = true) (ha : audit d live stop start l)
    (D : Data O μ ν i) (F : Sym.Frame O φ rs xs gs J)
    (B : ShortNextRank.Base xs (last xs cs)) (T : ShortNextRank.Flags φ μ ν)
    (hl : start ≤ i) (hr : i < stop) (f : cocycles φ)
    (he : series (Ext f) 3 = (Ext.proj f).ker) : live.testBit i = true := by
  cases h : live.testBit i with
  | true => rfl
  | false =>
    obtain ⟨r,hs,hc⟩ := audit_mem ha hl hr h
    exact False.elim ((sound D F f hv).excludes hc B T he)

#print axioms restrict
end Gruppen2048.Fifth.ShortNextForms
