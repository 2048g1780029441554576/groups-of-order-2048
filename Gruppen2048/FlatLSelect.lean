module
public import Gruppen2048.FlatLAlign

/-! Die Quadrate und die Produkte mit einem B-Vertreter erzwingen
die kleinen, elementarabelschen Markenräume. -/
@[expose] public section
namespace Gruppen2048.Flat.L

open Binary Chain PC
variable {i : I} {d : ℕ} {G : Type} [Group G]

theorem raw_mul {j : K i →* G} (hj : Function.Injective j) {g : G} {t : T}
    (h : RawRuns j g t) (x y : K i) :
    rawAct t (x*y) = rawAct t x * rawAct t y := by
  apply hj
  apply mul_right_cancel (b := g)
  rw [← h,map_mul,map_mul,← mul_assoc,h,mul_assoc,h,mul_assoc]

namespace Coord
variable {p : Frame G 6} (c : Coord p i) (ch : Chart p.core d) [Finite G]

theorem select (he : Nat.card (series G 1) = Nat.card (series G 2) * 4)
    (hs : ∀ x, p.toAxes.A (ch.s x) = 0)
    {t : Vec d → T} (h0 : t 0 = 0) (hr : ∀ x, RawRuns c.map (ch.s x) (t x)) :
    ∃ a : Vec d → U, LabelsOk i a ∧ (∃ x, bval i (a x) = true) ∧
       ∀ x, Runs c.map (ch.s x) (a x) := by
  have ht : Nat.card (series G 1) = 64 := by rw [he,p.toTower.size (by decide) (by decide)]; decide
  have hh (x y : Vec d) : ∃ k : Fin 64, c.map (phi k) * ch.s (x+y) = ch.s x * ch.s y := by
    let l : Fin 64 → series G 1 := fun k => ⟨c.map (phi k),c.phi_mem k⟩
    have hu : Function.Bijective l := (Nat.bijective_iff_injective_and_card _).mpr ⟨by
      intro a b h
      have ha : c.map (phi a) = c.map (phi b) := congrArg (fun v : series G 1 => v.val) h
      exact Fin.ext ((phi_inv i _).symm.trans ((congrArg below (c.inj ha)).trans (phi_inv _ _))),
      by rw [ht,Nat.card_fin]⟩
    obtain ⟨k,hk⟩ := hu.2 ⟨_,p.phi_factor ch hs x y⟩
    have hm : c.map (phi k) = (ch.f x y).val := congrArg (fun v : series G 1 => v.val) hk
    exact ⟨k,by rw [hm];exact inv_mul_cancel_right _ _⟩
  choose k hk using hh
  have hc (x y : Vec d) (u : K i) :
      rawAct (t x) (rawAct (t y) u)*phi (k x y) = phi (k x y)*rawAct (t (x+y)) u := by
    apply c.inj
    apply mul_right_cancel (b := ch.s (x+y))
    rw [map_mul,map_mul,mul_assoc,hk,← mul_assoc,← hr,mul_assoc,← hr,
      mul_assoc (c.map (phi _)),← hr,← mul_assoc (c.map (phi _)),hk,mul_assoc]
  have hn (x) : (t x).val < num i := by
    have h := hc x x
    simp only [Third.twice,h0,(neutral i _).1] at h
    apply validGood i (t x) (raw_mul c.inj (hr x) _ _) (k x x) _ (h w) (h z)
    apply c.inj
    apply mul_right_cancel (b := ch.s x)
    have hsq := hk x x
    rw [Third.twice,ch.zero,mul_one] at hsq
    rw [← hr,hsq,mul_assoc]
  have prod (x y) : prodTag i (t x) (t y) = t (x+y) := by
    have h (u : K i) : rawAct (t x) (rawAct (t y) u) =
        phi (k x y)*rawAct (t (x+y)) u*(phi (k x y))⁻¹ :=
      (eq_mul_inv_iff_mul_eq.mpr (hc x y u))
    rw [prodTag,h,h]
    exact validLook i _ _
  obtain ⟨y,hy⟩ := p.marked_B ch hs
  have hb := c.mark (hn y) (hr y) hy
  have small (x) : (t x).val < dimN i :=
    tag_pair _ _ _ (hn x) (hn y) hb (by rw [prod]; exact hn _)
  let a (x) : U := ⟨(t x).val,lt_of_lt_of_le (small x) (dim_bound i)⟩
  have ha (x) : rawTag i (a x) = t x := by
    apply Fin.ext
    simp [rawTag,a,small]
  refine ⟨a,⟨?_,?_,small⟩,⟨y,?_⟩,?_⟩
  · exact Fin.ext (congrArg (fun x : T => x.val) h0)
  · intro x y
    have h := tag_add i (a x) (a y) (small x) (small y)
    rw [ha,ha,prod] at h
    exact Fin.ext h
  · rw [bval,ha]
    exact hb
  intro x u
  rw [act,ha]
  exact hr x u

end Coord
end Gruppen2048.Flat.L
