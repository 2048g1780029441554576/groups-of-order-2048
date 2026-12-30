module
public import Gruppen2048.FlatWPlanes
public import Gruppen2048.FlatVTreePilot

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Forest
open Planes

structure Tables where
  tree : ℕ → ℕ
  links : ℕ → ℕ
  ends : ℕ → ℕ
  paths : ℕ → ℕ

abbrev count := 23216
abbrev nlinks := 6994
def cut (x a k : ℕ) := (x >>> a) % 2^k
def form (x : ℕ) : Form := ⟨x%64,Nat.mod_lt _ (by decide)⟩
def vertex (x : ℕ) : Point :=
  let i : Index := ⟨⟨cut x 15 4,Nat.mod_lt _ (by decide)⟩,x.testBit 19,x.testBit 21⟩
  let n := cut x 6 9
  if hi : Active i then
    if hn : n < (grids i).size then
      if ha : (Tab.value (atlas i) n).testBit (form x).val = true then
        pointAt ⟨i,hi,⟨n,hn⟩⟩ (form x) ha
      else pilot1
    else pilot1
  else pilot1
def key (p : Point) :=
  (p.s.i.old.val+16*p.s.i.rho.toNat+64*p.s.i.eps.toNat)*32768+p.s.n.val*64+p.a.val
def parent (x : ℕ) := cut x 22 15
def shift (x : ℕ) := form (x >>> 37)
def witness (x : ℕ) : ProofRow :=
  ⟨cut x 43 11,cut x 54 11,cut x 65 11,cut x 76 11,cut x 87 11,cut x 98 11⟩
def comm (x : ℕ) := cut x 109 11
def child (x : ℕ) := cut x 0 15

namespace Tables
variable (d : Tables)
def pt (i : ℕ) := vertex (d.tree i)
def up (i : ℕ) := parent (d.tree i)
def root (i : ℕ) := count ≤ d.up i
instance (i : ℕ) : Decidable (d.root i) := by unfold root;infer_instance

def good (i x : ℕ) := Fast.check (d.pt (parent x),shift x) (d.pt i) (witness x) (comm x)
instance (i x : ℕ) : Decidable (d.good i x) := by unfold good;infer_instance

def trans (x : ℕ) := move (witness x).cols (d.pt (parent x)).s (shift x)

def land (i : ℕ) : ℕ → ℕ
  | 0 => i
  | k+1 => if d.root i then i else land (d.up i) k

def act (i : ℕ) (u : Plane) : ℕ → Plane
  | 0 => u
  | k+1 => if d.root i then u else act (d.up i) (d.trans (d.tree i) u) k

def okTree (i : ℕ) :=
  (count ≤ i+1 ∨ key (d.pt i) < key (d.pt (i+1))) ∧
  (d.root i ∨ d.good i (d.tree i)) ∧ d.root (d.land i 7)
instance (i : ℕ) : Decidable (d.okTree i) := by unfold okTree;infer_instance

def tip (m : ℕ) := cut (d.ends m) 0 16
def side (m : ℕ) (b : Bool) : Plane :=
  let x := d.ends m >>> (if b then 400 else 16)
  ⟨cut x 0 64,cut x 64 64,cut x 128 64,cut x 192 64,cut x 256 64,cut x 320 64⟩

instance : DecidableEq Plane := by
  rintro ⟨a,b,c,d,e,f⟩ ⟨g,h,i,j,k,l⟩
  exact decidable_of_iff (a = g ∧ b = h ∧ c = i ∧ d = j ∧ e = k ∧ f = l) (by simp)

def okLink (m : ℕ) :=
  let x := d.links m
  child x < count ∧ parent x < count ∧ d.good (child x) x ∧
  d.land (child x) 7 = d.tip m ∧ d.land (parent x) 7 = d.tip m ∧
  d.act (child x) unit 7 = d.side m false ∧
  d.act (parent x) (d.trans x unit) 7 = d.side m true
instance (m : ℕ) : Decidable (d.okLink m) := by unfold okLink;dsimp only;infer_instance

def step (i q : ℕ) := d.paths ((d.up i-count)*64+q)
def dist (i q : ℕ) := d.step i q % 8
def okPath (i q : ℕ) :=
  let x := d.step i q
  let m := cut x 3 13
  let w := form (x >>> 16)
  let b := x.testBit 22
  d.dist i q = 0 ∨
    (m < nlinks ∧ d.tip m = i ∧ (get (d.side m b) w).val = q ∧
      d.dist i (get (d.side m (!b)) w).val < d.dist i q)
instance (i q : ℕ) : Decidable (d.okPath i q) := by unfold okPath;dsimp only;infer_instance

def okPaths (i : ℕ) := d.root i → ∀ q : Form, d.okPath i q.val
instance (i : ℕ) : Decidable (d.okPaths i) := by unfold okPaths;infer_instance
def weight (i : ℕ) :=
  if d.root i then summ (fun q => if d.dist i q = 0 then 1 else 0) 64 else 0

end Tables
end Forest
end Gruppen2048.Flat.V
