module

public import Gruppen2048.FifthState
public import Gruppen2048.FifthFiber

/-! Stabilisatoren mit Kettengliedern ungerader Ordnung: Wirkt ein solches Glied auf der Faser trivial, darf es entfallen. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.State

open Descent

/-- Jedes Glied hat Index höchstens zwei oder erfüllt P. -/
def Mix {Γ : Type} [Group Γ] (P : Γ → Prop) : List Γ → Prop
  | [] => True
  | g::l => Mix P l ∧ (P g ∨ ∀ d ∈ cl (g::l), d ∈ cl l ∨ g⁻¹*d ∈ cl l)

theorem Mix.map {Γ Δ : Type} [Group Γ] [Group Δ] (π : Γ →* Δ) {P : Γ → Prop} {R : Δ → Prop} (hPR : ∀ g, P g → R (π g)) :
    ∀ l : List Γ, Mix P l → Mix R (l.map π)
  | [],_ => trivial
  | g::l,h => by
    refine ⟨Mix.map π hPR l h.1,h.2.imp (hPR g) fun h2 d hd => ?_⟩
    rw [← List.map_cons,cl_map] at hd
    obtain ⟨k,hk,rfl⟩ := hd
    rw [cl_map]
    refine (h2 k hk).imp (fun h => ⟨k,h,rfl⟩) fun h => ⟨_,h,by rw [map_mul,map_inv]⟩

theorem Mix.attach {Γ : Type} [Group Γ] (H : Subgroup Γ) {P : Γ → Prop} : ∀ l : List H, Mix P (l.map H.subtype) → Mix (fun g : H => P g.1) l
  | [],_ => trivial
  | g::l,h => by
    refine ⟨Mix.attach H l h.1,h.2.imp id fun h2 d hd => ?_⟩
    have hd' : H.subtype d ∈ cl ((g::l).map H.subtype) := by rw [cl_map]; exact ⟨d,hd,rfl⟩
    have back (y : H) (hy : H.subtype y ∈ cl (l.map H.subtype)) : y ∈ cl l := by
      rw [cl_map] at hy; obtain ⟨z,hz,he⟩ := hy; exact H.subtype_injective he ▸ hz
    exact (h2 _ hd').imp (back d) fun h => back _ (by rw [map_mul,map_inv]; exact h)

theorem Prim.mix {Γ : Type} [Group Γ] {P : Γ → Prop} : ∀ l : List (Γ × ℕ), Prim l → (∀ x ∈ l, x.2 = 2 ∨ P x.1) → Mix P (l.map Prod.fst)
  | [],_,_ => trivial
  | (g,p)::l,⟨h1,_,h3,h4⟩,h2 => by
    refine ⟨Prim.mix l h1 fun x hx => h2 x (List.mem_cons_of_mem _ hx),?_⟩
    rcases h2 _ List.mem_cons_self with hp | hp
    · right
      intro h hh
      have hp : p = 2 := hp
      subst hp
      obtain ⟨i,hi,k,hk,rfl⟩ := cl_split two_pos h3 h4 rfl hh
      interval_cases i
      · left; simpa using hk
      · right; simpa using hk
    · exact .inl hp

/-- Zählung auf der Faser, wenn Glieder ungerader Ordnung dort still sind. -/
theorem St.mixed {n a : ℕ} {es : List Elt} {c : ℕ} (h : St n a (State.trim n es) c) {Γ X M : Type} [Group Γ] [MulAction Γ X] [AddCommGroup M] {f : ℕ → M}
    (hM : Model M n a f) {q : M → X} (hq : Function.Injective q) (ts : List (Γ × ℕ)) (hr : List.Forall₂ (Aff n f q) es (ts.map Prod.fst)) (hp : Prim ts)
    (ho : List.Forall₂ (fun e t => t.2 = 2 ∨ still n e = true) es ts) (hS : ∀ g ∈ ts.map Prod.fst, g ∈ fixS (Set.range q)) :
    Cnt (cl (ts.map Prod.fst)) (Set.range q) c := by
  let S := Set.range q
  let P : Γ → Prop := fun g => ∀ x ∈ S, g•x = x
  let q' : M → S := fun m => ⟨q m,m,rfl⟩
  have hq' : Function.Bijective q' := ⟨fun a b h => hq (congrArg Subtype.val h),fun ⟨x,m,hm⟩ => ⟨m,Subtype.ext hm⟩⟩
  -- still heißt trivial auf der Faser
  have hP : ∀ x ∈ ts, x.2 = 2 ∨ P x.1 := by
    have key : ∀ (es : List Elt) (ts : List (Γ × ℕ)), List.Forall₂ (Aff n f q) es (ts.map Prod.fst) → List.Forall₂ (fun e t => t.2 = 2 ∨ still n e = true) es ts →
        (∀ g ∈ ts.map Prod.fst, g ∈ fixS (Set.range q)) → ∀ x ∈ ts, x.2 = 2 ∨ P x.1 := by
      intro es ts h1 h2 hS
      induction h2 with
      | nil => exact fun x hx => absurd hx List.not_mem_nil
      | @cons e t es ts h3 _ ih =>
        rw [List.map_cons,List.forall₂_cons] at h1
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · refine h3.imp id fun hs => ?_
          have hx1 := hS x.1 List.mem_cons_self
          have hA : Aff n f q' e (onS S ⟨x.1,hx1⟩) := by
            obtain ⟨θ,a1,a2,a3⟩ := h1.1
            exact ⟨θ,a1,a2,fun m => Subtype.ext (a3 m)⟩
          have h4 := still_one hM hq' hs hA
          intro y hy
          exact congrArg Subtype.val (DFunLike.congr_fun h4 (⟨y,hy⟩ : S))
        · exact ih h1.2 (fun g hg => hS g (List.mem_cons_of_mem _ hg)) x hx
    exact key es ts hr ho hS
  set gs := ts.map Prod.fst with hgs
  have hmix : Mix P gs := Prim.mix ts hp hP
  let gs₀ : List (fixS (Γ := Γ) S) := gs.pmap Subtype.mk hS
  have h0 : gs₀.map (fixS (Γ := Γ) S).subtype = gs := by simp [gs₀,List.map_pmap]
  have hr' : List.Forall₂ (Aff n f q') es (gs₀.map (onS S)) := by
    rw [List.forall₂_map_right_iff]
    rw [← h0,List.forall₂_map_right_iff] at hr
    exact hr.imp fun e g ⟨θ,h1,h2,h3⟩ => ⟨θ,h1,h2,fun m => Subtype.ext (h3 m)⟩
  have hm : Mix (fun g : Equiv.Perm S => g = 1) (gs₀.map (onS S)) :=
    Mix.map (onS S) (P := fun g => P g.1) (R := fun g => g = 1) (fun g hg => Equiv.ext fun x => Subtype.ext (hg x.1 x.2)) _ (Mix.attach _ _ (h0.symm ▸ hmix))
  have key : ∀ (es : List Elt) (gs : List (Equiv.Perm S)), List.Forall₂ (Aff n f q') es gs → Mix (fun g : Equiv.Perm S => g = 1) gs →
      ∃ gs', List.Forall₂ (Aff n f q') (State.trim n es) gs' ∧ Half gs' ∧ cl gs' = cl gs := by
    intro es gs hr
    induction hr with
    | nil => exact fun _ => ⟨[],.nil,trivial,rfl⟩
    | @cons e g es gs he _ ih =>
      intro hh
      obtain ⟨gs',h1,h2,h3⟩ := ih hh.1
      have skip (hg : g = 1) : cl gs = cl (g::gs) := le_antisymm (cl_mono g gs) (cl_le (by rw [hg]; exact one_mem _) le_rfl)
      cases hs : still n e
      · have e1 : cl (g::gs') = cl (g::gs) := le_antisymm (cl_le (head_mem g gs) (h3.le.trans (cl_mono g gs)))
            (cl_le (head_mem g gs') (h3.ge.trans (cl_mono g gs')))
        refine ⟨g::gs',by simp only [State.trim,List.filter_cons,hs,Bool.not_false,if_true]; exact .cons he h1,⟨h2,?_⟩,e1⟩
        rw [e1,h3]
        rcases hh.2 with hg | hg
        · intro d hd; left; rwa [skip hg]
        · exact hg
      · exact ⟨gs',by simp only [State.trim,List.filter_cons,hs]; exact h1,h2,h3.trans (skip (still_one hM hq' hs he))⟩
  obtain ⟨gs',h1,h2,h3⟩ := key es _ hr' hm
  obtain ⟨l,hl,-,hp,hc⟩ := h _ S M f hM q' hq'.1 gs' h1 h2 fun g _ => by
    rw [hq'.2.range_eq]; exact fun x => ⟨fun _ => Set.mem_univ _,fun _ => Set.mem_univ _⟩
  rw [h3] at hp hc
  rw [hq'.2.range_eq] at hc
  have e1 : cl gs = (cl gs₀).map (fixS (Γ := Γ) S).subtype := by rw [← cl_map,h0]
  refine ⟨l.map Subtype.val,by rw [List.length_map,hl],?_,?_,?_⟩
  · intro x hx; obtain ⟨y,-,rfl⟩ := List.mem_map.mp hx; exact y.2
  · rw [List.pairwise_map]
    refine hp.imp fun {x y} h g hg he => ?_
    rw [e1] at hg
    obtain ⟨k,hk,rfl⟩ := hg
    exact h (onS S k) (by rw [cl_map]; exact ⟨k,hk,rfl⟩) (Subtype.ext he)
  · intro y hy
    obtain ⟨x,hx,g,hg,he⟩ := hc ⟨y,hy⟩ (Set.mem_univ _)
    rw [cl_map] at hg
    obtain ⟨k,hk,rfl⟩ := hg
    exact ⟨x.1,List.mem_map_of_mem hx,k.1,by rw [e1]; exact ⟨k,hk,rfl⟩,congrArg Subtype.val he⟩

end Gruppen2048.Fifth.State
