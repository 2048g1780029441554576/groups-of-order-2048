module
public import Gruppen2048.FlatLMap
public import Gruppen2048.FlatLBitForms

@[expose] public section
namespace Gruppen2048.Flat.L
open Binary
set_option maxHeartbeats 2000000
set_option Elab.async false

def pack3 (a b c : Bool) : U :=
  ⟨(a.toNat + 2*b.toNat + 4*c.toNat)%8,by omega⟩

def take3 (f : D → Bool) := pack3 (f 0) (f 1) (f 2)
def pfx (x : X) := take3 (bool ∘ x)

theorem pbit (x : X) (k : D) (h : k.val < 3) :
    (pfx x).val.testBit k.val = bool (x k) := by
  have hh : ∀ a b c : Bool, (pack3 a b c).val.testBit 0 = a ∧
      (pack3 a b c).val.testBit 1 = b ∧ (pack3 a b c).val.testBit 2 = c := by decide +kernel
  obtain ⟨ha,hb,hc⟩ := hh (bool (x 0)) (bool (x 1)) (bool (x 2))
  fin_cases k
  · exact ha
  · exact hb
  · exact hc
  · contradiction

theorem pfx_plus (x y : X) : pfx (x+y) = add (pfx x) (pfx y) := by
  have he : ∀ a b : U, (∀ k : D, k.val < 3 → a.val.testBit k.val = b.val.testBit k.val) →
      a = b := by decide +kernel
  apply he
  intro k hk
  rw [pbit _ _ hk,Pi.add_apply,bool_add,bitadd,pbit _ _ hk,pbit _ _ hk]

theorem pfx_surj : Function.Surjective pfx := by
  intro u
  refine ⟨fun i => field (u.val.testBit i.val),?_⟩
  simp only [pfx,take3,Function.comp_apply,to_bool]
  revert u
  decide +kernel

def std (s : Node) (x : X) := tab s (pfx x)

theorem has_std (s : Node) (t : U) : has s t = true ↔ ∃ x, std s x = t := by
  rw [(state_ok s).2.2.2.1]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨x,rfl⟩ := pfx_surj u
    exact ⟨x,hu⟩
  rintro ⟨x,hx⟩
  exact ⟨_,hx⟩

def standard (s : Node) (q : Form) : Data 4 :=
  ⟨idx s,std s,⟨by
    have hz : pfx 0 = 0 := by simp [pfx,take3,bool]; rfl
    rw [std,hz,(state_ok s).1],
    fun x y => by rw [std,pfx_plus]; exact (state_ok s).2.2.2.2 _ _,
    fun x => (state_ok s).2.2.1 _⟩,by
    obtain ⟨u,hu⟩ := (state_ok s).2.1
    obtain ⟨x,rfl⟩ := pfx_surj u
    exact ⟨x,hu⟩,q⟩

def tagCoord (s : Node) (k : D) (u : U) := (invTag s u).val.testBit k.val

theorem get_bit (s : Node) (k : D) (hk : k.val < rank (row s)) (x : X) :
    tagCoord s k (std s x) = bool (x k) := by
  rw [tagCoord,std,bits_ok,decide_eq_true hk,Bool.true_and, pbit _ _ (lt_of_lt_of_le hk (start_ok _).2.2.2)]

theorem keep (s : Node) (L : Lin4) : (∀ x, std s x = std s (L x)) ↔ Fix (rank (row s)) L := by
  constructor
  · intro ht k hk x
    apply bool_inj
    rw [← get_bit s k hk,← ht,get_bit _ _ hk]
  intro h x
  apply same_tab
  intro k hk
  have h3 := lt_of_lt_of_le hk (start_ok _).2.2.2
  rw [pbit _ _ h3,pbit _ _ h3,h _ hk]

def Full (s : Node) (a : Data 4) := ∀ t, (∃ x, a.t x = t) ↔ has s t = true

theorem full_node (a : Data 4) : ∃ s, idx s = a.i ∧ Full s a := by
  classical
  let f := fun t => decide (∃ x, a.t x = t)
  have he (t : U) : (word f).val.testBit t.val = true ↔ ∃ x, a.t x = t := by
    rw [bit_word,decide_eq_true_iff]
  have hv : Valid a.i (word f) := by
    refine ⟨(he 0).mpr ⟨0,a.ht.zero⟩,?_,?_,?_⟩
    · intro u hu
      obtain ⟨x,rfl⟩ := (he _).mp hu
      exact a.ht.bound x
    · obtain ⟨x,hx⟩ := a.mark
      exact ⟨_,(he _).mpr ⟨x,rfl⟩,hx⟩
    intro u v hu hv
    obtain ⟨x,rfl⟩ := (he _).mp hu
    obtain ⟨y,rfl⟩ := (he _).mp hv
    exact (he _).mpr ⟨_,a.ht.plus x y⟩
  obtain ⟨s,hi,ht⟩ := cover _ _ hv
  exact ⟨s,hi,fun t => by rw [← ht]; exact (he t).symm⟩

end Gruppen2048.Flat.L
