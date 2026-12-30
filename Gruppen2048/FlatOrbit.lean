module

public import Gruppen2048.FlatBits

/-! Jeder Punkt steigt zu einem Vertreter ab. Eine unter allen
Erzeugerwechseln abgeschlossene Farbe trennt ihn von allen übrigen. -/

@[expose] public section

namespace Gruppen2048.Flat.Index

open PC PC.Mark

variable {c : Index} {vs rs : List ℕ} {ts : LineTable}

structure Orbits (c : Index) (vs : List ℕ) (ts : LineTable) (rs : List ℕ) : Prop where
  valid : rs ⊆ vs
  different : (rs.map c.color).Nodup
  stable : ∀ a ∈ ts, ∀ x ∈ vs, ∃ y ∈ vs, (x,y) ∈ a ∧ c.color x = c.color y
  descend : ∀ x ∈ vs, x ∈ rs ∨ ∃ a ∈ ts, ∃ y ∈ vs, (x,y) ∈ a ∧ c.rank y < c.rank x

theorem verify_sound (h : c.verify vs ts rs = true) : Orbits c vs ts rs := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hv,hr⟩,ht⟩,he⟩,hd⟩ := h
  have hrow := fun a ha => rowOK_sound hv (List.all_eq_true.mp ht a ha)
  refine ⟨?_,hd,fun a ha => (hrow a ha).1,?_⟩
  · intro x hx
    have hs := List.all_eq_true.mp hr _ hx
    rw [← mem_flags hs hv,← he,Nat.testBit_or,Bool.or_eq_true]
    exact .inl ((mem_flags hs hr).mpr hx)
  · intro x hx
    have hs := List.all_eq_true.mp hv _ hx
    have hm := (mem_flags hs hv).mpr hx
    rw [← he,Nat.testBit_or,Bool.or_eq_true,mem_flags hs hr,mem_down] at hm
    refine hm.imp_right ?_
    rintro ⟨a,ha,hm⟩
    have hl : (c.lowers a).all c.sane = true := by
      apply List.all_eq_true.mpr
      intro y hy
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      exact ((hrow a ha).2 _ (List.mem_filter.mp hp).1).1
    rw [mem_flags hs hl] at hm
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hp,hd⟩ := List.mem_filter.mp hp
    exact ⟨a,ha,y,((hrow a ha).2 _ hp).2,hp,of_decide_eq_true hd⟩

def shade (c : Index) (vs : List ℕ) (x : ℕ) :=
  singleBases (vs.filter fun y => c.color x == c.color y)

theorem one_carries {x y : ℕ} {a : List (ℕ × ℕ)} (hp : (x,y) ∈ a) :
    carries a [x] [y] = true := by
  simp only [carries,List.all_cons,List.all_nil,Bool.and_true,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem]
  exact ⟨(x,y),hp,rfl,List.mem_singleton_self _⟩

theorem Orbits.trap (h : Orbits c vs ts rs) {x : ℕ} (hx : x ∈ vs) :
    trapped vs ts (c.shade vs x) [x] = true := by
  simp only [trapped,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.contains_iff_mem]
  constructor
  · refine ⟨[x],List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simp⟩,rfl⟩,?_⟩
    simp [combos]
  intro s hs
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
  obtain ⟨hu,hc⟩ := List.mem_filter.mp hu
  refine ⟨by simpa using hu,?_⟩
  intro a ha
  obtain ⟨v,hv,hp,he⟩ := h.stable a ha u hu
  exact ⟨[v],List.mem_map.mpr ⟨v,List.mem_filter.mpr
    ⟨hv,beq_iff_eq.mpr ((beq_iff_eq.mp hc).trans he)⟩,rfl⟩,one_carries hp⟩

theorem avoid {x y : ℕ} (hne : c.color x ≠ c.color y) :
    avoids (c.shade vs x) [y] = true := by
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
  have hn : u ≠ y := by
    rintro rfl
    exact hne (beq_iff_eq.mp (List.mem_filter.mp hu).2)
  simp [combos,hn]

variable {r : Code} {p : List ℕ} {t : Code → ℕ → Bool} {gs : Moves} {as : LineTable}

theorem Orbits.reach (h : Orbits c vs ts rs) (hb : Bounded r) (ha : GoodActions r ts)
    {G : Type} [Group G] (x : ℕ) (hx : x ∈ vs) (hg : HasBasis p 1 G (r,[x])) :
    ∃ b ∈ singleBases rs, HasBasis p 1 G (r,b) := by
  induction x using WellFounded.induction (measure c.rank).wf with
  | h x ih =>
    rcases h.descend x hx with hm | ⟨a,hm,y,hy,hp,hd⟩
    · exact ⟨[x],List.mem_map.mpr ⟨_,hm,rfl⟩,hg⟩
    obtain ⟨g,f,hg',hl⟩ := ha a hm
    exact ih y hd hy (hg.slide hb hg' hl (by simpa [combos] using one_carries hp))

theorem block (hm : Marked p r gs) (hr : Ready p t r) (hpos : 0 < p.length)
    (hv : viable r t = vs) (ha : LineActions r gs as)
    (hsub : ∀ a ∈ as, a ∈ ts) (hg : GoodActions r ts)
    (hc : c.verify vs ts rs = true) :
    BasisBlock p 1 r (singleBases rs) := by
  subst vs
  have h := verify_sound hc
  have hw : ∀ b ∈ singleBases rs, GoodBasis 1 (viable r t) b := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact single_good (List.mem_map.mpr ⟨x,h.valid hx,rfl⟩)
  obtain ⟨H,_,hh,xs,hp⟩ := hm.sound
  refine ⟨?_,fun b hb => (hw b hb).sound hp hh hr,?_,?_⟩
  · intro G _ _ hG hparent
    obtain ⟨b,hb,hb'⟩ := (singleBases_cover (viable r t)).candidates rfl
      (fun _ => single_good) hG hpos hr hparent
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact h.reach hm.bound hg x hx hb'
  · intro G K _ _ _ _ b hb hG hK h₁ h₂
    exact (hw b hb).unique hp hh hpos hr hG hK h₁ h₂
  · apply List.pairwise_map.mpr
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp h.different).imp_of_mem
    intro x y hx hy hn
    exact hm.basisApart hr hpos ha (hw _ (List.mem_map.mpr ⟨_,hx,rfl⟩))
      (hw _ (List.mem_map.mpr ⟨_,hy,rfl⟩)) (trapped_of_subset hsub (h.trap (h.valid hx)))
      (avoid hn)

end Gruppen2048.Flat.Index
