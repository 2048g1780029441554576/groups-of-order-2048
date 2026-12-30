module
public import Gruppen2048.FlatLStandard
public import Gruppen2048.FlatLReduce

@[expose] public section
namespace Gruppen2048.Flat.L
open Binary
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {s t : Node} {a b : Data 4} {m : Move} {y : X} {q : Form}

theorem re_twice (hy : cval a.i (a.t y) = false) :
    Function.Involutive (a.rearg y) := by
  intro x
  have hh : y + y = 0 := by funext i; exact twice _
  have hx : cval a.i (a.t (a.rearg y x)) = cval a.i (a.t x) := by
    unfold Data.rearg
    cases he : cval a.i (a.t x)
    · simp [he]
    simp only [ite_true,a.ht.plus,(inc _ _ _ (a.ht.bound x) (a.ht.bound y)).2,hy,he]
    rfl
  rw [Data.rearg,hx]
  unfold Data.rearg
  cases cval a.i (a.t x) <;> simp [add_assoc,hh]

def rear (hy : cval a.i (a.t y) = false) : Lin4 where
  toFun := a.rearg y
  invFun := a.rearg y
  left_inv := re_twice hy
  right_inv := re_twice hy
  map_add' := by
    intro x z
    have hh : y + y = 0 := by funext i; exact twice _
    simp only [Data.rearg,a.ht.plus,(inc _ _ _ (a.ht.bound x) (a.ht.bound z)).2]
    cases cval a.i (a.t x) <;> cases cval a.i (a.t z) <;> simp [add_add_add_comm x y z y,hh]
    all_goals abel
  map_smul' := by
    intro r x
    rcases casesF r with rfl|rfl <;> simp [Data.rearg,a.ht.zero,c0]

def Fits (s : Node) (q : Form) (a : Data 4) : Prop :=
  a.i = idx s ∧ ∃ L : Lin4, (∀ x, a.t (L x) = std s x) ∧
    ∀ x, a.qval (L x) = (valQ q x ^^ shift s (pfx x))

theorem Fits.full (h : Fits s q a) : Full s a := by
  obtain ⟨_,L,hL,_⟩ := h
  intro u
  rw [has_std]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨L.symm w,by rw [← hL,L.apply_symm_apply]⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,hL x⟩

theorem Fits.step (h : Fits s q a) (hm : a.Moves b m y) (ht : Link s m t) : Fits t q b := by
  obtain ⟨hi,L,hL,hq⟩ := h
  obtain ⟨he,hj,hb,hy,hr⟩ := hm
  obtain ⟨_,hd,hk⟩ := ht
  have hc : cval a.i (a.t y) = false := hy.symm ▸ he.2
  have ha (x : X) : a.t (a.rearg y (L x)) = adjust (idx s) m (tab s (pfx x)) := by
    unfold Data.rearg adjust
    rw [a.ht.plus,hL,std,hi]
    split <;> simp [hy,a.ht.zero,zadd]
  refine ⟨by rw [hj,hi,hd],L.trans (rear hc),?_,?_⟩
  · intro x
    change b.t (a.rearg y (L x)) = _
    rw [hb,Function.comp_apply,ha,hi]
    exact (hk (pfx x)).1.symm
  intro x
  change b.qval (a.rearg y (L x)) = _
  rw [hr,re_twice hc (L x),hq,ha,hi,(hk (pfx x)).2,Bool.xor_assoc]

theorem Fits.next (h : Fits s q a) (hm : a.Moves b m y) :
    ∃ t, row t = row s ∧ Fits t q b := by
  obtain ⟨t,ht⟩ := link_next s m (h.1 ▸ hm.1) ((h.full _).mp ⟨y,hm.2.2.2.1⟩)
  exact ⟨t,ht.1,h.step hm ht⟩

theorem Fits.linear (h : Fits s q a) (he : a.Linear b) : Fits s q b := by
  obtain ⟨hi,L,hL,hq⟩ := h
  obtain ⟨hj,M,hM,hr⟩ := he
  refine ⟨hj.trans hi,L.trans M.symm,fun x => ?_,fun x => ?_⟩
  · rw [LinearEquiv.trans_apply,hM,M.apply_symm_apply,hL]
  rw [LinearEquiv.trans_apply,hr,M.apply_symm_apply,hq]

def root (c : Row) (q : Form) := standard (start c) q

theorem at_start (c : Row) (q : Form) : Fits (start c) q (root c q) :=
  ⟨rfl,LinearEquiv.refl _ _,fun _ => rfl,fun x => by rw [(start_ok _).2.1,Bool.xor_false]; rfl⟩

end Gruppen2048.Flat.L
