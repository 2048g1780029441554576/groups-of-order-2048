module
public import Gruppen2048.FlatVWholeFibre

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

def Point.concrete (v : Point) (b : Form) : Triple v.s.i.N :=
  let d := v.s.data v.a b
  let h := v.link
  let hf := v.ok.1
  let u := (v.s.eligible_iff d).mp ((v.s.top_free v.a b).mpr v.ok.2)
  let a := (meets_iff v.s.x v.s.y d.r d.s d.d).mp u.2.2.2.1
  let c := (meets_iff v.s.x v.s.z d.r d.t d.e).mp u.2.2.2.2.1
  let g := (meets_iff v.s.y v.s.z d.s d.t d.f).mp u.2.2.2.2.2.1
  ⟨⟨act v.s.x,d.r,u.1,varied_cross hf b 0⟩,
   ⟨act v.s.y,d.s,u.2.1,varied_cross hf b 2⟩,
   ⟨act v.s.z,d.t,u.2.2.1,varied_cross hf b 5⟩,d.d,d.e,d.f,
   ⟨h.1.varied v.s.hi hf b 1,a.1,a.2⟩,
   ⟨h.2.1.varied v.s.hi hf b 3,c.1,c.2⟩,
   ⟨h.2.2.varied v.s.hi hf b 4,g.1,g.2⟩,u.2.2.2.2.2.2.1⟩

def raw (u : Param) := u.1.concrete u.2
theorem raw_eq (u : Param) : raw u = triple u :=
  Site.determine (show u.1.s.Matches (raw u) from ⟨rfl,rfl,rfl⟩) (u.1.fitsSite u.2) (u.1.fields u.2).symm

theorem raw_good (u : Param) : Valid (raw u) := by rw [raw_eq];exact good u

variable {i j : Index} {p : Triple i.N} {t : Triple j.N}

def Arrow (p : Triple i.N) (t : Triple j.N) (m : Columns) :=
  ∃ (g : Images t.M) (x y z : t.M), Link p g x y z ∧ columnsOf t g x y z = m

theorem Arrow.band {u v : Param} {m : Columns} (a : Arrow (raw u) (raw v) m) : Across u v m := by
  rw [raw_eq,raw_eq] at a
  obtain ⟨g,x,y,z,h,rfl⟩ := a
  exact h.band

def vec (p : Triple i.N) (a : p.M) : Bits := ⟨a.low.low.flag,a.low.flag,a.flag⟩

theorem vec_proj (a : p.M) : Bits.proj p a = vec p a := by
  obtain ⟨⟨⟨k,l⟩,m⟩,n⟩ := a
  cases l <;> cases m <;> cases n <;> rfl

def decoded (t : Triple j.N) (a : ℕ) : t.M :=
  ⟨⟨⟨fromNum j (a%256), a.testBit 8⟩, a.testBit 9⟩, a.testBit 10⟩

theorem decode_all (v : t.M) : ∃ n : Fin 2048, decoded t n = v := by
  obtain ⟨⟨⟨k,l⟩,m⟩,n⟩ := v
  let a := num k + l.toNat*256 + m.toNat*512 + n.toNat*1024
  have ha := num_lt k
  have he : ∀ i : Fin 256, ∀ l m n : Bool,
      let a := i.val + l.toNat*256 + m.toNat*512 + n.toNat*1024
      a < 2048 ∧ a%256 = i.val ∧ a.testBit 8 = l ∧ a.testBit 9 = m ∧ a.testBit 10 = n := by decide +kernel
  obtain ⟨h,h₁,h₂,h₃,h₄⟩ := he ⟨_,ha⟩ l m n
  refine ⟨⟨a,h⟩,?_⟩
  change Step.M.mk (Step.M.mk (Step.M.mk (fromNum j (a%256)) (a.testBit 8)) (a.testBit 9)) (a.testBit 10) = _
  have hi : fromNum j (num k) = k := by
    apply num_inj
    change num k % 128 + (if decide (128 ≤ num k) then 128 else 0) = num k
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  rw [show a%256 = num k from h₁,hi,show a.testBit 8 = l from h₂,
    show a.testBit 9 = m from h₃,show a.testBit 10 = n from h₄]

end Gruppen2048.Flat.V
