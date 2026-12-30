module
public import Gruppen2048.ShortMarkBits

/-! Bei ungeraden Stufen liefert der Markenlauf eine elementare affine Wirkung. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open State Descent Gruppen2048.Fifth.Sym
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
open scoped Pointwise
variable {Γ M : Type} [Group Γ] [AddCommGroup M] [DistribMulAction Γ M] {n a : ℕ} {f : ℕ → M}
  {μ : M →+ (ℕ → ZMod 2)} {D : Sect} (H : Marked M n a f μ D)

def oddRun (es : List (List Vec × ℕ)) (D : Sect) (y : ℕ) (cs : List (Option (List ℕ))) :=
  (run (fun T S => (Descent.comp (T,(0,0)) (S,(0,0))).1)
    (fun T m => mkv D.mb (comb T (secv D m).1 (secv D m).2)) y es cs).map fun p =>
    (p.1,p.2.map fun t => (elt D (secv D y) t.1,t.2))

theorem odd_count {es : List (List Vec × ℕ)} {gs : List (Γ × ℕ)} (hr : Reps H.calcs es gs)
    (hp : Prim gs) {y c : ℕ} {cs : List (Option (List ℕ))} {O : List ℕ}
    (hy : y < 2^D.k) (ha : D.a = 0) {ls : List (Elt × ℕ)}
    (h : oddRun es D y cs = some (O,ls)) (hc : Slice D.ks.length ls (2^(2^D.ks.length)-1) c) :
    (∀ m ∈ O, m < 2^D.k) ∧ (∀ z : Set M, (∃ m ∈ O, lab μ m = z) ↔ ∃ g ∈ cl (gs.map Prod.fst), g • lab μ y = z) ∧
      Cnt (stab (cl (gs.map Prod.fst)) (lab μ y)) (lab μ y) c := by
  unfold oddRun at h
  obtain ⟨⟨O',s⟩,hq,he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨ts,t1,t2,t3,t4,t5⟩ := run_sound H.calcs y hy es gs cs O' s hr hp hq
  refine ⟨t4,t5,?_⟩
  have h0 : μ (valM n f (secv D y)) = mbit y := by rw [H.val,H.sec_mk y hy]
  have hts (g : Γ) (hg : g ∈ ts.map Prod.fst) : g • lab μ y = lab μ y := by
    have : g ∈ stab (cl (gs.map Prod.fst)) (lab μ y) := t3 ▸ Subgroup.subset_closure hg
    exact this.2
  have hm : Model μ.ker D.ks.length 0 H.kap := ha ▸ H.sub_model
  let q := fun x : μ.ker => valM n f (secv D y) + x.1
  have hi : Function.Injective q := fun _ _ he => Subtype.ext (add_left_cancel he)
  have key : ∀ (s : List (List Vec × ℕ)) (ts : List (Γ × ℕ)), Reps H.calcs s ts →
      (∀ g ∈ ts.map Prod.fst, g • lab μ y = lab μ y) →
      Reps (points Γ hm hi) (s.map fun t => (elt D (secv D y) t.1,t.2)) ts := by
    intro s ts hr
    induction hr with
    | nil => exact fun _ => .nil
    | @cons a b l l' h _ ih =>
      intro hs
      refine .cons ⟨H.aff h.1.1 h.1.2 _ ?_,h.2⟩ (ih fun g hg => hs g (List.mem_cons_of_mem _ hg))
      have h5 := hs b.1 List.mem_cons_self
      have h6 : b.1 • valM n f (secv D y) ∈ lab μ y := by
        rw [← h5]; exact Set.smul_mem_smul_set h0
      exact (show μ _ = mbit y from h6).trans h0.symm
  have hh := hc.done rfl hm hi ts (key s ts t1 hts) t2
  rw [t3,show Set.range q = lab μ y from H.fiber_eq y hy] at hh
  exact hh

def Verified (es : List (List Vec × ℕ)) (s : Spot) : Prop :=
  (spot es s.K s.y s.cs s.key s.O = true ∧
   St s.K.ks.length s.K.a (s.key.map (dec s.K.ks.length (s.K.ks.length+s.K.a))) s.c) ∨
  (s.y < 2^s.K.k ∧ s.K.a = 0 ∧ ∃ ls, oddRun es s.K s.y s.cs = some (s.O,ls) ∧
      Slice s.K.ks.length ls (2^(2^s.K.ks.length)-1) s.c)

#print axioms odd_count
end Gruppen2048.Fifth.ShortMark
