module

public import Gruppen2048.LayerProjected
public import Gruppen2048.LayerRapid

/-! Eine feste Nummerierung der oberen Koeffizienten erlaubt
Rang- und Zugehörigkeitstests mit denselben gepackten Spalten. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Packed

open Third Third.Pairing

variable {d k m n : ℕ}

abbrev Slot (d k : ℕ) := Pair d × Fin k
abbrev Space (d k : ℕ) := Pair d → Vec k

structure Grid (d k m : ℕ) where
  slot : Fin m → Slot d k
  onto : Function.Surjective slot
  count : m = Fintype.card (Pair d) * k

namespace Grid

def make (s : Fin m → Slot d k) (hm : m = Fintype.card (Pair d) * k)
    (hi : ∀ i j, s i = s j → i = j) : Grid d k m :=
  ⟨s,((Fintype.bijective_iff_injective_and_card s).mpr
    ⟨fun i j => hi i j,by rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,hm]⟩).2,hm⟩

variable (g : Grid d k m)

def flat : Space d k →ₗ[F] Vec m where
  toFun p i := p (g.slot i).1 (g.slot i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inj : Function.Injective g.flat := by
  intro p q he
  funext a b
  obtain ⟨i,hi⟩ := g.onto (a,b)
  have hh : p (g.slot i).1 (g.slot i).2 = q (g.slot i).1 (g.slot i).2 := congrFun he i
  rw [hi] at hh
  exact hh

def single (a : Slot d k) (p : Pair d) : Vec k := if p = a.1 then unit a.2 else 0

theorem single_diag (a : Slot d k) (x : Vec d) :
    diag (single a) x = (x a.1.val.1 * x a.1.val.2) • unit a.2 := by
  simp [diag,bil,single,smul_ite]

theorem single_sum (p : Space d k) : p =
    ∑ a : Pair d, ∑ i : Fin k, p a i • single (a,i) := by
  funext b
  simp [Finset.sum_apply,single,smul_ite,vec_units]

def Cert (K : Submodule F (Space d k)) (ws : List ℕ) : Prop :=
  K.map g.flat = Eval.span m ws

theorem cert (K : Submodule F (Space d k)) (ws : List ℕ)
    (h1 : ∀ i : Fin ws.length, ∃ p ∈ K, g.flat p = unpack m (ws.get i))
    (h2 : ∀ p ∈ K, g.flat p ∈ Eval.span m ws) : g.Cert K ws := by
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact h2 p hp
  · refine Submodule.span_le.mpr ?_
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
    exact h1 i

theorem entry (ws : List ℕ) (i : Fin ws.length) : unpack m (ws.get i) ∈ Eval.span m ws :=
  Submodule.subset_span (List.mem_map_of_mem (List.get_mem ws i))

variable {g} {K L : Submodule F (Space d k)} {xs ys : List ℕ}

theorem Cert.join (hx : g.Cert K xs) (hy : g.Cert L ys) : g.Cert (K ⊔ L) (xs++ys) := by
  rw [Cert,Submodule.map_sup,hx,hy,Eval.span,Eval.span,Eval.span,List.map_append]
  rw [← Submodule.span_union]
  congr 1
  ext
  simp

theorem Cert.dim (hx : g.Cert K xs) (hb : ∀ w ∈ xs, w < 2 ^ m)
    (hd : n + bitRank xs = m) : Module.finrank F (Space d k ⧸ K) = n := by
  have he := Submodule.finrank_quotient_add_finrank K
  have hr : Module.finrank F K = bitRank xs := by
    rw [bitRank_eq m _ hb,(K.equivMapOfInjective g.flat g.inj).finrank_eq,hx]
    rfl
  have hh : Module.finrank F (Space d k) = m := by
    rw [g.count]; simp [Space,Module.finrank_pi_fintype]
  rw [hr,hh] at he
  exact Nat.add_right_cancel (he.trans hd.symm)

theorem Cert.member (hx : g.Cert K xs) {b : ℕ} (p : Space d k) (hp : g.flat p = unpack m b)
    (hb : ∀ w ∈ b::xs, w < 2 ^ m) : p ∈ K ↔ bitRank (b::xs) = bitRank xs := by
  rw [Eval.aug_rank m b xs hb,← hp,← hx]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨y,hy,he⟩ => g.inj he ▸ hy⟩

#print axioms Cert.dim
#print axioms Cert.member

end Grid
end Gruppen2048.Binary.Fourth.Layer.Packed
