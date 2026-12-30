module
public import Gruppen2048.FlatWIdentity

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
open Bits
variable {i : Index} {p t : Triple i.N} {e : p.M ≃* t.M}

def Drift (p : Triple i.N) (x y : p.M) :=
  Off (p.inc i.W) x y ∨ i.rho = false ∧ Off (p.inc i.W) (p.inc i.H*x) y

theorem h_cancel : ∀ l r c, let i : Index := ⟨l,r,c⟩
    ∀ a : Bool, i.H * extra i true a = 1 ∨ i.H * extra i true a = i.W := by decide +kernel

theorem drift {n : Fin (grids i).size} (hi : Active i) (hp : Valid p)
    (hs : (Site.mk i hi n).Matches p) {s r : Step i.N} {x y : p.M}
    (hx : Stamp p.inc x s) (hy : Stamp p.inc y r) {d : Addr i}
    (hd : s.α = act d) (he : r.α = act d)
    (hn : y = tailWord p.X p.Y p.Z (proj p x).x (proj p x).y (proj p x).z) :
    Drift p x y := by
  obtain ⟨k,hk,h⟩ := low_form hi hp hs hx hd
  rw [← hn] at h
  have hc : s.α = shifted r.α k := Stamp.change p.inj hy (h ▸ hx)
  have hl : Least r.α := he.symm ▸ (act_normal hi d).2.toLeast
  have hl' : Least s.α := hd.symm ▸ (act_normal hi d).2.toLeast
  obtain ⟨_,hk₁,hk₂⟩ := hl.fixed hl' hk hc
  rw [h]
  obtain ⟨a,b⟩ := k
  change a = 1 ∨ a = L.v at hk₁
  change (b && i.rho) = false at hk₂
  cases b
  · left
    rcases hk₁ with rfl|rfl
    · left;exact (congrArg (· * y) (map_one p.inc)).trans (one_mul y)
    right;rfl
  right
  refine ⟨by simpa using hk₂,?_⟩
  rw [← mul_assoc,← map_mul]
  have hu : i.H * (⟨a,true⟩ : i.N) = 1 ∨ i.H * (⟨a,true⟩ : i.N) = i.W := by
    rcases hk₁ with rfl|rfl
    · exact h_cancel i.old i.rho i.eps false
    exact h_cancel i.old i.rho i.eps true
  rcases hu with hu|hu
  · left;rw [hu,map_one,one_mul]
  right;rw [hu]

theorem Standard.drifts (h : Standard e) {n : Fin (grids i).size} (hi : Active i)
    (hs : (Site.mk i hi n).Matches p) (ht : Valid t) (hk : (Site.mk i hi n).Matches t)
    (hm : Matrix.ofIso e = Matrix.unit) :
    Drift t (e p.X) t.X ∧ Drift t (e p.Y) t.Y ∧ Drift t (e p.Z) t.Z := by
  have hx : proj t (e p.X) = X := congrArg Matrix.x hm
  have hy : proj t (e p.Y) = Y := congrArg Matrix.y hm
  have hz : proj t (e p.Z) = Z := congrArg Matrix.z hm
  refine ⟨drift hi ht hk (h.stamp p.own.one) t.own.one hs.1 hk.1 ?_,
    drift hi ht hk (h.stamp p.own.two) t.own.two hs.2.1 hk.2.1 ?_,
    drift hi ht hk (h.stamp p.own.three) t.own.three hs.2.2 hk.2.2 ?_⟩
  · simp [hx,X,tailWord]
  · simp [hy,Y,tailWord]
  simp [hz,Z,tailWord]

variable {u v : Param} {g : GroupOf u ≃* GroupOf v}

theorem Aligned.drifts (h : Aligned g) (hm : matrix g = Matrix.unit) :
    Drift (triple v) (g (triple u).X) (triple v).X ∧
    Drift (triple v) (g (triple u).Y) (triple v).Y ∧
    Drift (triple v) (g (triple u).Z) (triple v).Z := by
  have he := h.site
  obtain ⟨⟨s,a,ha,ca⟩,b⟩ := u
  obtain ⟨⟨r,c,hc,cc⟩,d⟩ := v
  change s = r at he
  subst r
  let l : Point := ⟨s,a,ha,ca⟩
  let q : Point := ⟨s,c,hc,cc⟩
  have hu : Standard (p:=l.model b) (t:=q.model d) g :=
    aligned_standard _ h.1 h.2.1 h.2.2
  exact hu.drifts s.hi (l.fitsSite b) (q.valid d) (q.fitsSite d) hm

noncomputable def lastBit (v : Param) := (triple v).inc v.1.s.i.W

theorem Aligned.equal (h : Aligned g)
    (hx : Off (lastBit v) (g (triple u).X) (triple v).X)
    (hy : Off (lastBit v) (g (triple u).Y) (triple v).Y)
    (hz : Off (lastBit v) (g (triple u).Z) (triple v).Z) : u = v := by
  have he := h.site
  obtain ⟨⟨s,a,ha,ca⟩,b⟩ := u
  obtain ⟨⟨r,c,hc,cc⟩,d⟩ := v
  change s = r at he
  subst r
  let l : Point := ⟨s,a,ha,ca⟩
  let q : Point := ⟨s,c,hc,cc⟩
  have hu : Standard (p:=l.model b) (t:=q.model d) g :=
    aligned_standard _ h.1 h.2.1 h.2.2
  have hr := hu.actual_eq (q.valid d) hx hy hz
  have hf : s.data a b = s.data c d := (l.fields b).symm.trans (hr.trans (q.fields d))
  obtain ⟨rfl,rfl⟩ := data_inj s hf
  rfl

#print axioms Aligned.equal
#print axioms Aligned.drifts
end Steps
end Gruppen2048.Flat.V
