module
public import Gruppen2048.FlatVSix

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {s : Site}

def code6 (a b c d e f : Bool) : Form :=
  ⟨a.toNat + 2*d.toNat + 4*b.toNat + 8*e.toNat + 16*f.toNat + 32*c.toNat,
    by have u (v : Bool) : v.toNat ≤ 1 := by cases v <;> decide
       have := u a;have := u b;have := u c;have := u d;have := u e;have := u f;omega⟩

theorem code6_bits : ∀ a b c d e f,
    let k := (code6 a b c d e f).val
    k.testBit 0 = a ∧ k.testBit 2 = b ∧ k.testBit 5 = c ∧ k.testBit 1 = d ∧
    k.testBit 3 = e ∧ k.testBit 4 = f := by decide +kernel

def Near (a b : i.N) := let k := a⁻¹*b
                        (k.low = 1 ∨ k.low = v) ∧ (k.flag && i.rho) = false

theorem Near.split {a b : i.N} (h : Near a b) :
    ∃ x y : Bool, (i.rho = true → x = false) ∧ b = a * extra i x y := by
  let k := a⁻¹*b
  have hh : i.rho = true → k.flag = false := by
    intro he
    have hu : (k.flag && i.rho) = false := h.2
    rwa [he,Bool.and_true] at hu
  have ht : ∃ y : Bool, k = extra i k.flag y := by
    have h' : k.low = 1 ∨ k.low = v := h.1
    rcases h' with hy|hy
    · exact ⟨false,by change k = ⟨1,k.flag⟩;rw [← hy]⟩
    exact ⟨true,by change k = ⟨v,k.flag⟩;rw [← hy]⟩
  obtain ⟨y,hy⟩ := ht
  exact ⟨_,y,hh,by rw [← hy];exact (mul_inv_cancel_left _ _).symm⟩

theorem Six.cover {x y : Six i.N} (hr : Near x.r y.r) (hs : Near x.s y.s) (ht : Near x.t y.t)
    (hd : Near x.d y.d) (he : Near x.e y.e) (hf : Near x.f y.f) :
    ∃ a b : Form, FreeH i a ∧ y = x.varyAll a b := by
  obtain ⟨a,a',ha,ea⟩ := hr.split
  obtain ⟨b,b',hb,eb⟩ := hs.split
  obtain ⟨c,c',hc,ec⟩ := ht.split
  obtain ⟨d,d',hd,ed⟩ := hd.split
  obtain ⟨e,e',he,ee⟩ := he.split
  obtain ⟨f,f',hf,ef⟩ := hf.split
  refine ⟨code6 a b c d e f,code6 a' b' c' d' e' f',?_,?_⟩
  · intro h
    rw [ha h,hb h,hc h,hd h,he h,hf h];rfl
  obtain ⟨j,k,l,m,n,o⟩ := code6_bits a b c d e f
  obtain ⟨j',k',l',m',n',o'⟩ := code6_bits a' b' c' d' e' f'
  simp only [varyAll,vary,j,k,l,m,n,o,j',k',l',m',n',o',← ea,← eb,← ec,← ed,← ee,← ef]

theorem square_match {r : Step i.N} {x : Addr i} (hx : r.α = act x) :
    Near (baseSq i x) r.q := sq_diff (r:=solo x) (s:=r) hx.symm

theorem Site.Matches.conn {p : Triple s.i.N} (h : s.Matches p) (hp : Valid p) : s.conn := by
  obtain ⟨hx,hy,hz⟩ := h
  have ha : Carries p p.X (act s.x) := hx ▸ (show Carries p p.X p.r.α from p.own.one.push)
  have hb : Carries p p.Y (act s.y) := hy ▸ (show Carries p p.Y p.s.α from p.own.two.push)
  have hc : Carries p p.Z (act s.z) := hz ▸ (show Carries p p.Z p.t.α from p.own.three.push)
  have hxy := p.rs.cross
  have hxz := p.rt.cross
  have hyz := p.st.cross
  rw [hx,hy] at hxy
  rw [hx,hz] at hxz
  rw [hy,hz] at hyz
  have e := products s.i s.hi
  exact ⟨pair_good s.hi (must_fill hp e ha hb) (must_fill hp e hb ha) (hp.phi p.d (by simp [rows])) hxy,
    pair_good s.hi (must_fill hp e ha hc) (must_fill hp e hc ha) (hp.phi p.e (by simp [rows])) hxz,
    pair_good s.hi (must_fill hp e hb hc) (must_fill hp e hc hb) (hp.phi p.f (by simp [rows])) hyz⟩

theorem Site.Matches.split {p : Triple s.i.N} (h : s.Matches p) (hp : Valid p) :
    ∃ a b : Form, FreeH s.i a ∧ actual p = s.data a b := by
  obtain ⟨u,v,w⟩ := h.conn hp
  obtain ⟨hx,hy,hz⟩ := h
  exact Six.cover (x:=s.base) (y:=actual p) (square_match hx) (square_match hy) (square_match hz)
    (relation_match p.rs hx hy u s.hi) (relation_match p.rt hx hz v s.hi) (relation_match p.st hy hz w s.hi)
end Gruppen2048.Flat.V
