module
public import Gruppen2048.FlatVGridAll
public import Gruppen2048.FlatVCompare
public import Gruppen2048.FlatVProducts

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

structure Site where
  i : Index
  hi : Active i
  n : Fin (grids i).size

theorem book_pos (i : Index) : 0 < (book i).len := by
  obtain ⟨l,r,e⟩ := i
  fin_cases l <;> cases r <;> cases e <;> decide +kernel

def address (i : Index) (n : ℕ) : Addr i := ⟨n % (book i).len,Nat.mod_lt _ (book_pos i)⟩

namespace Site
variable (s : Site)
def x := address s.i ((grids s.i).X s.n)
def y := address s.i ((grids s.i).Y s.n)
def z := address s.i ((grids s.i).Z s.n)

def Matches (p : Triple s.i.N) := p.r.α = act s.x ∧ p.s.α = act s.y ∧ p.t.α = act s.z

end Site

theorem Ordered.site {i : Index} {p : Triple i.N} (h : Ordered p) :
    ∃ n : Fin (grids i).size, (Site.mk i h.active_index n).Matches p := by
  obtain ⟨x,y,z,hl,hx,hy,hz⟩ := h.cover (products i h.active_index)
  have he := (geometry i).sift (comparison i h.active_index) hl
  obtain ⟨n,ax,ay,az⟩ := Grid.cover (grid_all i) he
  have ea (u : Addr i) : address i u = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
  refine ⟨n,?_⟩
  simp only [Site.Matches,Site.x,Site.y,Site.z,ax,ay,az,ea]
  exact ⟨hx,hy,hz⟩

theorem site_iff {G : Type} [Group G] [Finite G] : Shape G 4 3 2 ↔
    ∃ (s : Site) (t : Triple s.i.N), s.Matches t ∧ Ordered t ∧ Nonempty (t.M ≃* G) := by
  constructor
  · intro hg
    obtain ⟨i,p,h,hg⟩ := ordered_iff.mp hg
    obtain ⟨n,hn⟩ := h.site
    exact ⟨⟨i,h.active_index,n⟩,p,hn,h,hg⟩
  rintro ⟨s,t,_,h,hg⟩
  exact ordered_iff.mpr ⟨_,t,h,hg⟩

#print axioms site_iff
end Gruppen2048.Flat.V
