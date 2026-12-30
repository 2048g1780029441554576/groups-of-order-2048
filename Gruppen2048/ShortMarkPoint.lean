module
public import Gruppen2048.ShortMarkCount

/-! Bahn ohne Stabilisatorwörter für die verbleibenden kleinen ungeraden Fälle. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open State Descent
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Γ E Y : Type} [Group Γ] [MulAction Γ Y]

def explore (act : E → ℕ → ℕ) (y : ℕ) : List (E × ℕ) → List ℕ
  | [] => [y]
  | (e,p)::es =>
    let O := explore act y es
    bif has O (act e y) then O else powers act e p O

theorem explore_ok (C : Calc E Γ Y) (y : ℕ) (hy : C.dom y) :
    ∀ es gs, Reps C es gs → Prim gs →
    (∀ n ∈ explore C.act y es, C.dom n) ∧
    ∀ z, (∃ n ∈ explore C.act y es, C.lab n = z) ↔ ∃ g ∈ cl (gs.map Prod.fst), g • C.lab y = z
  | [],_,.nil,_ => by
    refine ⟨by simpa [explore],?_⟩
    intro z
    simp [explore,cl]
  | (e,p)::es,(g,r)::gs,.cons hg hr,hp => by
    obtain ⟨hg,rfl⟩ := hg
    obtain ⟨hp1,hp2,hp3,hp4⟩ := hp
    obtain ⟨h4,h5⟩ := explore_ok C y hy es gs hr hp1
    rw [explore,List.map_cons]
    dsimp only
    cases hb : has (explore C.act y es) (C.act e y) with
    | true =>
      rw [Bool.cond_true]
      obtain ⟨k,hk,hky⟩ := (h5 _).mp ⟨_,has_iff.mp hb,(C.rep_act hg y hy).2.symm⟩
      refine ⟨h4,fun z => (h5 z).trans ⟨?_,?_⟩⟩
      · rintro ⟨x,hx,h⟩; exact ⟨x,cl_mono g _ hx,h⟩
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨i,-,t,ht,rfl⟩ := cl_split hp2.pos hp3 hp4 rfl hx
        have hpow : ∀ i : ℕ, ∃ k ∈ cl (gs.map Prod.fst), k • C.lab y = g^i • C.lab y := by
          intro i
          induction i with
          | zero => exact ⟨1,one_mem _,by simp⟩
          | succ i ih =>
            obtain ⟨m,hm,h6⟩ := ih
            refine ⟨g*m*g⁻¹*k,mul_mem (hp4 m hm).1 hk,?_⟩
            rw [mul_smul,hky,pow_succ',mul_smul g,← h6,← mul_smul,← mul_smul]; congr 1; group
        obtain ⟨t',ht',h7⟩ := pow_pull hp4 i t ht
        obtain ⟨m,hm,h6⟩ := hpow i
        exact ⟨t'*m,mul_mem ht' hm,by rw [h7,mul_smul,mul_smul,h6]⟩
    | false =>
      rw [Bool.cond_false]
      obtain ⟨h6,h7⟩ := powers_mem C hg p _ h4
      refine ⟨h6,fun z => (h7 z).trans ⟨?_,?_⟩⟩
      · rintro ⟨i,hi,t,ht,rfl⟩
        obtain ⟨x,hx,he⟩ := (h5 _).mp ⟨t,ht,rfl⟩
        exact ⟨g^i*x,mul_mem (pow_mem (Subgroup.subset_closure List.mem_cons_self) _)
          (cl_mono g _ hx),by rw [mul_smul,he]⟩
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨i,hi,t,ht,rfl⟩ := cl_split hp2.pos hp3 hp4 rfl hx
        obtain ⟨n,hn,he⟩ := (h5 _).mpr ⟨t,ht,rfl⟩
        exact ⟨i,hi,n,hn,by rw [he,mul_smul]⟩

#print axioms explore_ok
end Gruppen2048.Fifth.ShortMark
