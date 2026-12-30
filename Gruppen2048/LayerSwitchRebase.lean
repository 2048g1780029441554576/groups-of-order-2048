module

public import Gruppen2048.LayerSwitchShear

/-! Zwischen zwei verschiedenen unteren Koordinaten gibt es zu jeder
zulässigen Scherung einen oberen Versatz. Beim Addieren einer Restscherung
ändert sich dieser Versatz modulo J genau um den Wert von restMap. -/

@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third Third.Layers Third.Layers.Model
attribute [local instance] lowerGroup restGroup

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r)

def Rebase (x y : Lower r) (p : Params d e h k) (v : Pair d → Vec k) :=
  ∃ (i : o.GroupAt x ≃* o.GroupAt y) (w : Twist A.s → Vec h),
    Above (parent A (o.g+x.val.1)) (parent A (o.g+y.val.1)) i (midMove A.s p.1) w ∧
    (∀ a, w (firstFactor A.s a) = p.2.1 a) ∧ Exact (fun u t =>
      o.cocycle (x,0) u t - o.cocycle (y,0) (i u) (i t) - bil v u.val.1 t.val.1)

variable {o} {x y z : Lower r} {p q : Params d e h k} {u v : Pair d → Vec k}

theorem Rebase.exists_of_move (o : Start r) (hp : lowerMap r p = x-y) :
    ∃ v, o.Rebase x y p v := by
  have he : x = moveLower y p := by
    change x = y + lowerMap r p
    rw [hp,add_sub_cancel]
  have hg : x.val.1 = y.val.1 + motionMap A.s A.S A.B (p.2.1,p.1) :=
    congrArg (fun z : Lower r => z.val.1) he
  have hh : o.g + x.val.1 = o.g + y.val.1 + motionMap A.s A.S A.B (p.2.1,p.1) := by
    rw [hg,add_assoc]
  obtain ⟨i,w,hi,hw⟩ := prescribed p.1 A p.2.1 _ _ hh
  obtain ⟨v,hv⟩ := (o.liftable_matrix x y hi hw hg).mpr ⟨p.2.2,he⟩
  exact ⟨v,i,w,hi,hw,hv⟩

theorem Rebase.classes (h : o.Rebase x y p v) :
    o.classOf (x,0) = o.classOf (y,v) := by
  obtain ⟨i,w,hi,_,he⟩ := h
  exact (o.shift_equiv x y v).mpr ⟨i,fun t => congrArg Prod.snd (hi.down t),he⟩

theorem Rebase.compose (h1 : o.Rebase x y p u) (h2 : o.Rebase y z q v) :
    o.Rebase x z (p+q) (u+v) := by
  obtain ⟨i,w,hi,hw,l,hl⟩ := h1
  obtain ⟨j,f,hj,hf,m,hm⟩ := h2
  have down (a) : (i a).val.1 = a.val.1 := congrArg Prod.snd (hi.down a)
  refine ⟨i.trans j,fun a => w a + f (midMove A.s p.1 a),
    ⟨fun a => ?_,fun a => ?_⟩,fun a => ?_,fun a => l a + m (i a),fun a b => ?_⟩
  · rw [MulEquiv.trans_apply,hj.down,hi.down]
    generalize (parent A (o.g+x.val.1)).π a = t
    change (t.1+p.1 t.2+q.1 t.2,t.2) = (t.1+(p.1+q.1) t.2,t.2)
    rw [LinearMap.add_apply,add_assoc]
  · rw [MulEquiv.trans_apply,hj.coord,hi.coord,hi.down,add_assoc]
  · dsimp only
    rw [midMove_fst,hw,hf]
    rfl
  · have he := congrArg₂ (· + ·) (hl a b) (hm (i a) (i b))
    rw [zero_add] at he
    simp only [adjust,down,MulEquiv.trans_apply,map_mul i,bil,Pi.add_apply,smul_add,
      Finset.sum_add_distrib] at he ⊢
    exact Eq.trans (by abel) he

theorem Rebase.self (h : o.Rebase x x p u) : o.Offset x p.1 p.2.1 u := by
  obtain ⟨i,w,hi,hb,he⟩ := h
  exact ⟨i,⟨w,hi,hb⟩,he⟩

theorem Rebase.difference (h1 : o.Rebase y x p u) (ha : lowerMap r p = y-x)
    (t : Rest r) (h2 : o.Rebase y x (p+t.val) v) :
    o.Offset x t.val.1 t.val.2.1 (v-u) := by
  obtain ⟨l,hl⟩ := exists_of_move (x := x) (y := y) (p := -p) o (by rw [map_neg,ha,neg_sub])
  have e1 := hl.compose h1
  have e2 := hl.compose h2
  rw [neg_add_cancel] at e1
  rw [neg_add_cancel_left] at e2
  have he := e2.self.add e1.self
  have hn : -(l+u) = l+u := funext fun _ => neg_eq_of_add_eq_zero_left (twice _)
  rw [← hn,← sub_eq_add_neg,add_sub_add_left_eq_sub] at he
  simpa only [Prod.fst_zero,Prod.snd_zero,add_zero] using he

#print axioms Rebase.exists_of_move
#print axioms Rebase.classes
#print axioms Rebase.difference
end Gruppen2048.Binary.Fourth.Layer.Start
