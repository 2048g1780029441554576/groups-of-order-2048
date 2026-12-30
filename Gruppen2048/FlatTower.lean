module

public import Gruppen2048.FlatTest
public import Gruppen2048.FlatPlane

/-! Ein Paar aufeinanderfolgender primitiver Elemente erzeugt den
ganzen Rest der Reihe. Ein einziges z verschiebt jede Schicht. -/

@[expose] public section

namespace Gruppen2048.Flat

open scoped commutatorElement
open Chain PC

variable {G : Type} [Group G] {n i d e h : ℕ}

structure Tower (G : Type) [Group G] (n : ℕ) extends Axes G where
  long : 5 ≤ n
  stop : series G n = ⊥
  line : ∀ i, 2 ≤ i → i < n → Line G i

variable [Finite G]

theorem Shape.tower (s : Shape G d e (h+1)) : Nonempty (Tower G (h+5)) := by
  have hl := fun i hi hj => layer_line s.size (i := i) hi hj
  have hs : Start G := ⟨s.skip,hl 2 le_rfl (by omega),hl 3 (by decide) (by omega),
    hl 4 (by decide) (by omega)⟩
  obtain ⟨a⟩ := hs.axes
  exact ⟨a,by omega,s.size.series_eq_bot (by simp),fun i hi hj => hl i hi (by omega)⟩

namespace Tower

variable (p : Tower G n) {x y : G}

include p

omit [Finite G] in
theorem done (hi : n ≤ i) : series G i = ⊥ :=
  eq_bot_iff.mpr ((series_antitone hi).trans (le_of_eq p.stop))

theorem span (hi : 2 ≤ i) (K : Subgroup G)
    (hx : x ∈ series G i) (nx : x ∉ series G (i+1))
    (hy : y ∈ series G (i+1)) (ny : y ∉ series G (i+2))
    (h₁ : x ∈ K) (h₂ : y ∈ K) : series G i ≤ K := by
  have hi' : i < n := by
    by_contra! h
    rw [p.done h,Subgroup.mem_bot] at hx
    exact nx (hx ▸ one_mem _)
  have grow (j : ℕ) (hj : i ≤ j) (hn : j < n) :
      ∃ u ∈ K, u ∈ series G j ∧ u ∉ series G (j+1) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases h : j = i
      · exact h.symm ▸ ⟨x,h₁,hx,nx⟩
      by_cases h : j = i+1
      · subst j; exact ⟨y,h₂,hy,ny⟩
      obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
      obtain ⟨u,hu,hu',nu⟩ := ih k (by omega) (by omega) (by omega)
      exact ⟨u^2,K.pow_mem hu 2,p.s.later (by omega : 2 ≤ k) _ hu',
        mt (p.s.square_iff p.l₂ (by omega) (p.line k (by omega) (by omega))
          (p.line _ (by omega) hn) hu').mp nu⟩
  suffices ∀ j, i ≤ j → series G j ≤ K from this i le_rfl
  intro j hj
  by_cases hn : j ≤ n
  · induction hn using Nat.decreasingInduction with
    | self => rw [p.stop]; exact bot_le
    | of_succ j hj' ih =>
      obtain ⟨u,hu,hu',nu⟩ := grow j hj hj'
      intro v hv
      by_cases h : v ∈ series G (j+1)
      · exact ih (by omega) h
      exact (K.mul_mem_cancel_left hu).mp
        (ih (by omega) (mul_mem_of_index (p.line j (by omega) hj').index hu' hv nu h))
  · rw [p.done (by omega : n ≤ j)]; exact bot_le

theorem commute_span {K : Type} [Group K] (π : G →* K) (k : K) (hi : 2 ≤ i)
    (hx : x ∈ series G i) (nx : x ∉ series G (i+1))
    (hy : y ∈ series G (i+1)) (ny : y ∉ series G (i+2))
    (h₁ : Commute (π x) k) (h₂ : Commute (π y) k) :
    ∀ a ∈ series G i, Commute (π a) k := by
  have hl := p.span hi ((Subgroup.centralizer {k}).comap π) hx nx hy ny
    (Subgroup.mem_centralizer_singleton_iff.mpr h₁)
    (Subgroup.mem_centralizer_singleton_iff.mpr h₂)
  exact fun _ ha => Subgroup.mem_centralizer_singleton_iff.mp (hl ha)

theorem shift (hi : 2 ≤ i) (hn : i+1 < n) (hx : x ∈ series G i)
    (nx : x ∉ series G (i+1)) : ⁅x,p.z⁆ ∉ series G (i+2) := by
  induction i using Nat.strong_induction_on generalizing x with
  | ind i ih =>
    have go {y : G} (hy : y ∈ series G i) (ny : y ∉ series G (i+1))
        (hz : ⁅y,p.z⁆ ∉ series G (i+2)) : ⁅x,p.z⁆ ∉ series G (i+2) := by
      apply bit_one.mp
      rw [(p.line i hi (by omega)).br (p.line _ (by omega) hn) hy ny hx,
        bit_one.mpr nx,bit_one.mpr hz,one_mul]
    by_cases h : i = 2
    · subst i; exact go p.ht p.nt p.cz
    by_cases h : i = 3
    · subst i; exact go p.hu p.nu p.az
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
    obtain ⟨y,hy,ny⟩ := exists_square p.l₂ (by omega : 2 ≤ j) (p.line _ hi (by omega))
    apply go (p.s.later (by omega : 2 ≤ j) _ hy) ny
    rw [p.s.alternate p.l₂ (by omega) (p.line _ (by omega) (by omega))
      (p.line _ (by omega) hn) hy]
    exact ih j (by omega) (by omega) (by omega) hy
      (fun he => ny (p.s.later (by omega : 2 ≤ j+1) _ he))

theorem terminal (hi : 2 ≤ i) (hx : x ∈ series G i)
    (hc : ∀ j, i ≤ j → x ∈ series G j → ⁅x,p.z⁆ ∈ series G (j+2)) :
    x ∈ series G (n-1) := by
  have aux (k : ℕ) (hk : k < n) : x ∈ series G k := by
    induction k with
    | zero => rw [series_zero]; exact Subgroup.mem_top _
    | succ k ih =>
      by_cases h : i ≤ k
      · by_contra hn
        exact p.shift (by omega) hk (ih (by omega)) hn (hc k h (ih (by omega)))
      · exact series_antitone (by omega : k+1 ≤ i) hx
  exact aux _ (by have := p.long; omega)

end Tower
end Gruppen2048.Flat
