module

public import Gruppen2048.QuarticFlatAxes

/-! The central shear of the last two axes cancels in the square of a normalized lift. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Point

open Third PcDouble

open scoped commutatorElement

variable {n : ℕ} {a c : Point n} {b d : Vec 2}
variable (i : a.GroupOf b ≃* c.GroupOf d) (hb : a.Spans b)

noncomputable def axis (a : Point n) (b : Vec 2) (x : Vec n) : a.GroupOf b :=
  ⟨⟨x,0,0,0⟩,false⟩

theorem axis_mul (a : Point n) (b : Vec 2) (x y : Vec n) :
    a.axis b x * a.axis b y =
      a.elt b 0 (a.plane (a.p x) (a.p y)) (a.level x y) * a.axis b (x+y) := by
  rw [axis,axis,axis,elt,mk_ff,mk_ff]
  congr 1
  change Kernel.product _ _ = Kernel.product _ _
  simp [Kernel.product,polar,plane,level,bil]

include i hb in
theorem maps_axis (hd : c.Spans d) :
    ∃ g : BasisChange n, ∀ x, ∃ w z t, i (a.axis b x) = ⟨⟨g x,w,z,t⟩,false⟩ := by
  obtain ⟨k,hk⟩ := maps_tail i hb
  have ex (x) : ∃ u, i (a.axis b x) = ⟨u,false⟩ := by
    have hh := map_commutatorElement i (a.axis b x) (a.elt b 0 1 0)
    rw [comm_tail,hk,hk,comm_tail] at hh
    cases he : i (a.axis b x) with
    | mk u s =>
      cases s
      · exact ⟨u,rfl⟩
      rw [he] at hh
      have h := congrArg (fun y : c.GroupOf d => y.fst.t) hh
      simp [axis,elt] at h
  choose f hf using ex
  have hm (x y) : (f (x+y)).x = (f x).x + (f y).x := by
    have hh := map_mul i (a.axis b x) (a.axis b y)
    rw [axis_mul,map_mul,hk,hf,hf,hf,elt,mk_ff,mk_ff] at hh
    have h := congrArg (fun u : c.GroupOf d => u.fst.x) hh
    change 0 + (f (x+y)).x = _ at h
    rw [zero_add] at h
    exact h
  have hi (x) (hx : (f x).x = 0) : x = 0 := by
    have hh := (in_series i 1 (a.axis b x)).mp (by
      rw [hf]
      have he : (⟨f x,false⟩ : c.GroupOf d) = c.elt d (f x).w (f x).z (f x).t := by
        simp only [elt,← hx]
      rw [he]; exact c.first_all d hd _ _ _)
    obtain ⟨v,z,t,he,_,_⟩ := a.upper_one b hh
    exact congrArg (fun u : a.GroupOf b => u.fst.x) he
  obtain ⟨g,hg⟩ := linear_change _ hm hi
  exact ⟨g,fun x => ⟨(f x).w,(f x).z,(f x).t,by rw [hg,hf]⟩⟩

theorem read_one (h : BasisChange 2) (k : F)
    (ht : ∀ z t, i (a.elt b 0 z t) = c.elt d 0 z (t + k*z))
    (hw : ∀ v, ∃ z t, i (a.elt b v 0 0) = c.elt d (h v) z t)
    {x y : Vec n} {u : Vec 2} {z t : F}
    (hx : i (a.axis b x) = ⟨⟨y,u,z,t⟩,false⟩) :
    h (a.p x) = c.p y ∧ (k = 0 ∧ u = 0 ∨ k = 1 ∧ u = h (a.p x)) := by
  have he (v) : det (h (a.p x)) v = det (c.p y) v ∧ k * det (h (a.p x)) v = det u v := by
    obtain ⟨w,rfl⟩ := h.surjective v
    obtain ⟨s,r,hr⟩ := hw w
    have hh := map_commutatorElement i (a.axis b x) (a.elt b w 0 0)
    rw [comm_elt,ht,hx,hr,comm_elt] at hh
    have ha := congrArg (fun g : c.GroupOf d => g.fst.z) hh
    have ht' := congrArg (fun g : c.GroupOf d => g.fst.t) hh
    simp only [axis,elt,Bool.false_eq_true,ite_false,add_zero,det_eq,
      show det 0 w = 0 by simp [det],zero_add] at ha ht'
    rw [det_change]
    exact ⟨ha,ht'⟩
  refine ⟨det_ext fun v => (he v).1,?_⟩
  rcases scalar_cases k with rfl|rfl
  · exact Or.inl ⟨rfl,det_ext fun v => by rw [← (he v).2,zero_mul]; simp [det]⟩
  exact Or.inr ⟨rfl,det_ext fun v => by rw [← (he v).2,one_mul]⟩

include i hb in
theorem separate (hd : c.Spans d) : ∃ m : Changes n 2, m • a = c := by
  obtain ⟨k,hk⟩ := maps_tail i hb
  obtain ⟨h,hr,hw⟩ := maps_plane i hb hd
  obtain ⟨g,hg⟩ := maps_axis i hb hd
  refine ⟨(g,h),(align_iff _ _).mpr ⟨?_,?_,hr⟩⟩
  · intro x
    obtain ⟨w,z,t,hx⟩ := hg x
    have he := map_pow i (a.axis b x) 2
    rw [hx,square_inner,axis,square_inner,hk] at he
    have hu := congrArg (fun u : c.GroupOf d => u.fst.t) he
    simp only [elt,level_diag,show a.polar (a.p x) 0 = 0 by simp [polar,plane],
      show a.plane 0 0 = 0 by simp [plane],zero_add] at hu
    apply toField_inj
    rcases (read_one i h k hk hw hx).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [plane] using hu
    · have hp : c.plane (h (a.p x)) (h (a.p x)) = a.plane (a.p x) (a.p x) := by
        change form c.r _ _ = form a.r _ _
        rw [← hr,form_change]
      rw [hp,one_mul,add_comm (a.plane _ _)] at hu
      exact add_right_cancel hu
  · intro x
    obtain ⟨w,z,t,hx⟩ := hg x
    exact (read_one i h k hk hw hx).1

end Gruppen2048.Binary.Fourth.Flat.Point
