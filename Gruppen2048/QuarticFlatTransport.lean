module

public import Gruppen2048.QuarticFlatExtend
public import Gruppen2048.QuarticFlatSeparate

/-! Transport of both scalar cocycles under changes of basis. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Point

open Third PcDouble

variable {n : ℕ} {a c : Point n} {g : BasisChange n} {h : BasisChange 2}

theorem Align.plane (e : Align a c g h) (w : Vec 2) :
    a.plane w w = c.plane (h w) (h w) := by
  change form a.r _ _ = form c.r _ _
  rw [← e.r,form_change]

set_option maxHeartbeats 650000 in
theorem Align.transport (e : Align a c g h) (b : Vec 2) :
    Nonempty (a.GroupOf b ≃* c.GroupOf (h b)) := by
  obtain ⟨j,hj0,hj⟩ := a.plane_normal.split (c.plane_normal.pull h) e.plane
  obtain ⟨k,hk0,hk⟩ := a.level_normal.split (c.level_normal.pull g)
    (fun x => by rw [level_diag,level_diag,e.q])
  let f : a.Kernel → c.Kernel := fun x =>
    ⟨g x.x,h x.w,x.z + j (a.p x.x),x.t + j x.w + k x.x⟩
  let s : c.GroupOf (h b) := ⟨⟨0,0,j b,0⟩,true⟩
  have hp (x y) : c.polar (h x) (h y) = a.polar x y := by rw [det_eq,det_eq,det_change]
  have h0 := c.plane_normal.left
  have h1 := c.plane_normal.right
  have h2 := c.level_normal.left
  have h3 := c.level_normal.right
  have h4 (x) : c.polar 0 x = 0 := by simp [polar,h0,h1]
  have h5 (x) : c.polar x 0 = 0 := by simp [polar,h0,h1]
  refine a.extend_iso b (c.card _) (fun x => ⟨f x,false⟩) s ?_ ?_ ?_ ?_ ?_
  · intro x y
    rw [mk_ff]
    congr 1
    change f (Kernel.product x y) = Kernel.product _ _
    apply Kernel.ext <;> simp only [f,Kernel.product,map_add,← e.p,hp]
    · linear_combination hj (a.p x.x) (a.p y.x)
    · linear_combination hj x.w y.w + hk x.x y.x
  · intro x
    dsimp only [s]
    rw [mk_ft,mk_tf]
    congr 1
    change Kernel.product (f (a.turn b x)) _ = Kernel.product _ (c.turn _ _)
    apply Kernel.ext <;> simp only [f,turn,Kernel.product,map_zero,map_add,← e.p,hp,
      h0,h1,h2,h3,h4,h5,zero_add,add_zero,← e.plane]
    · abel
    · linear_combination hj x.w (a.p x.x)
  · dsimp only [s]
    rw [mk_tt]
    congr 1
    change f (a.root b) = Kernel.product (Kernel.product _ (c.turn _ _)) _
    apply Kernel.ext <;> simp only [f,root,turn,Kernel.product,map_zero,h0,h2,h4,h5,hj0,hk0,
      add_zero,zero_add,tensor_add_self]
  · intro x he
    have hu : f x = 1 := congrArg (fun u : c.GroupOf (h b) => u.fst) he
    have hx : x.x = 0 := g.injective ((congrArg Kernel.x hu).trans (map_zero g).symm)
    have hw : x.w = 0 := h.injective ((congrArg Kernel.w hu).trans (map_zero h).symm)
    apply Kernel.ext hx hw
    · change x.z = 0
      simpa only [f,hx,map_zero,hj0,add_zero] using (show (f x).z = 0 from congrArg Kernel.z hu)
    · change x.t = 0
      simpa only [f,hx,hw,hj0,hk0,add_zero] using (show (f x).t = 0 from congrArg Kernel.t hu)
  · intro x he
    exact (by decide +kernel : true ≠ false) (congrArg (fun u : c.GroupOf (h b) => u.snd) he)

theorem iso_iff {b d : Vec 2} (hb : a.Spans b) (hd : c.Spans d) :
    Nonempty (a.GroupOf b ≃* c.GroupOf d) ↔ ∃ m : Changes n 2, m • a = c := by
  refine ⟨fun ⟨i⟩ => separate i hb hd,?_⟩
  rintro ⟨⟨g,h⟩,he⟩
  have e := (align_iff g h).mp he
  have hs : c.Spans (h b) := by
    intro w
    obtain ⟨v,rfl⟩ := h.surjective w
    obtain ⟨x,hx|hx⟩ := hb v
    · exact ⟨g x,Or.inl (by rw [hx,e.p])⟩
    exact ⟨g x,Or.inr (by rw [hx,map_add,e.p])⟩
  exact ⟨(e.transport b).some.trans (c.choice_iso d hd hs).some⟩

end Gruppen2048.Binary.Fourth.Flat.Point
