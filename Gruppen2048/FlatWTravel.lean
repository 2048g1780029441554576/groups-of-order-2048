module
public import Gruppen2048.FlatWTable

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Forest.Tables
open Planes
variable {d : Tables}
def ForestOK (d : Tables) := ∀ i, i < count → d.okTree i
def LinksOK (d : Tables) := ∀ i, i < nlinks → d.okLink i
def PathsOK (d : Tables) := ∀ i, i < count → d.okPaths i

theorem ForestOK.key_lt (h : d.ForestOK) {i j : ℕ} (a : i < j) (b : j < count) :
    key (d.pt i) < key (d.pt j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj : key (d.pt j) < key (d.pt (j+1)) :=
      (h j (by omega)).1.resolve_left (by omega)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with e|e
    · exact e.symm ▸ hj
    exact (ih e (by omega)).trans hj

theorem ForestOK.listing (h : d.ForestOK) :
    Function.Bijective (fun i : Fin count => d.pt i.val) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [Nat.card_fin,points]⟩
  intro i j he
  have e : key (d.pt i.val) = key (d.pt j.val) := congrArg key he
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with l|l|l
  · exact (ne_of_lt (h.key_lt l j.isLt) e).elim
  · exact l
  exact (ne_of_lt (h.key_lt l i.isLt) e.symm).elim

noncomputable def nameAt (d : Tables) (i : ℕ) (u : Plane) (q : Form) :=
  label (d.pt i,get u q)

theorem ForestOK.travel (h : d.ForestOK) {i : ℕ} (hi : i < count)
    (u : Plane) (q : Form) (k : ℕ) :
    d.land i k < count ∧ d.nameAt (d.land i k) (d.act i u k) q = d.nameAt i u q := by
  induction k generalizing i u with
  | zero => exact ⟨hi,rfl⟩
  | succ k ih =>
    by_cases hr : d.root i
    · rw [land,act,ite_eq_left hr,ite_eq_left hr]
      exact ⟨hi,rfl⟩
    rw [land,act,ite_eq_right hr,ite_eq_right hr]
    obtain ⟨ha,hb⟩ := ih (i:=d.up i) (Nat.lt_of_not_ge hr) (d.trans (d.tree i) u)
    exact ⟨ha,hb.trans (carry ((h i hi).2.1.resolve_left hr) u q)⟩

theorem ForestOK.ring (h : d.ForestOK) (k : d.LinksOK) {m : ℕ}
    (hm : m < nlinks) (q : Form) (b : Bool) :
    d.nameAt (d.tip m) (d.side m (!b)) q = d.nameAt (d.tip m) (d.side m b) q := by
  obtain ⟨hc,hp,hg,lc,lp,sc,sp⟩ := k m hm
  have e := (h.travel hc unit q 7).2
  have f := (h.travel hp (d.trans (d.links m) unit) q 7).2
  rw [lc,sc] at e
  rw [lp,sp] at f
  have he : d.nameAt (d.tip m) (d.side m true) q = d.nameAt (d.tip m) (d.side m false) q :=
    f.trans ((carry hg unit q).trans e.symm)
  cases b
  · exact he
  exact he.symm

theorem ForestOK.rest (h : d.ForestOK) (k : d.LinksOK) (g : d.PathsOK)
    {i : ℕ} (hi : i < count) (hr : d.root i) (q : Form) :
    ∃ r : Form, d.dist i r.val = 0 ∧ label (d.pt i,r) = label (d.pt i,q) := by
  suffices ∀ n : ℕ, ∀ q : Form, d.dist i q.val < n →
      ∃ r : Form, d.dist i r.val = 0 ∧ label (d.pt i,r) = label (d.pt i,q) from
    this _ q (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro a ha;omega
  | succ n ih =>
    intro a ha
    rcases g i hi hr a with hx | ⟨hm,he,hu,hd⟩
    · exact ⟨a,hx,rfl⟩
    let x := d.step i a.val
    have hh := h.ring k hm (form (x >>> 16)) (x.testBit 22)
    unfold nameAt at hh
    rw [he,show get (d.side (cut x 3 13) (x.testBit 22)) (form (x >>> 16)) = a
      from Fin.ext hu] at hh
    obtain ⟨r,hz,hh'⟩ := ih _ (lt_of_lt_of_le hd (Nat.le_of_lt_succ ha))
    exact ⟨r,hz,hh'.trans hh⟩

end Forest.Tables
end Gruppen2048.Flat.V
