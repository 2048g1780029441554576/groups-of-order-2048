module
public import Gruppen2048.FlatWWant

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
variable {K : Type} {f : Param → K} {u : Param}

theorem core_words : ∀ l r c, let i : Index := ⟨l,r,c⟩
    fromNum i 129 = i.b*i.H ∧ fromNum i 9 = i.b*⁅i.b,i.Z⁆ ∧
    fromNum i 3 = i.b*i.b^2 ∧ fromNum i 17 = i.b*⁅i.b,i.Z⁆^2 ∧ fromNum i 5 = i.b*i.b^4 ∧
    fromNum i 33 = i.b*i.Z ∧ fromNum i 40 = ⁅i.b,i.Z⁆*i.Z ∧ fromNum i 96 = i.Z^3 ∧
    fromNum i 160 = i.Z*i.H ∧ fromNum i 132 = i.H*i.b^4 := by decide +kernel

theorem decoded_words (u : Param) :
    let b := baseB u; let h := baseH u; let z := baseZ u; let d := decoded (triple u)
    d 129 = b*h ∧ d 9 = b*⁅b,z⁆ ∧ d 3 = b*b^2 ∧ d 17 = b*⁅b,z⁆^2 ∧ d 5 = b*b^4 ∧
    d 33 = b*z ∧ d 40 = ⁅b,z⁆*z ∧ d 96 = z^3 ∧ d 160 = z*h ∧ d 132 = h*b^4 := by
  let i := u.1.s.i
  obtain ⟨a,b,c,d,e,g,k,l,m,n⟩ := core_words i.old i.rho i.eps
  let j := (triple u).inc
  simp only [baseB,baseZ,baseH,← map_mul,← map_commutatorElement,← map_pow]
  exact ⟨congrArg j a,congrArg j b,congrArg j c,congrArg j d,congrArg j e,
    congrArg j g,congrArg j k,congrArg j l,congrArg j m,congrArg j n⟩

theorem decoded_outer (u : Param) (l m n : Bool) :
    decoded (triple u) (outerNum l m n) = baseZ u * tail u l m n := by
  rw [decoded,normal,tail,tailWord,← mul_assoc,← mul_assoc]
  cases l <;> cases m <;> cases n <;> rfl

theorem Can.flip {a b c : Bool} (h : Can f u
    (.lift (if a then 384 else 256) (if b then 640 else 512) (if c then 1152 else 1024))) :
    Flip f u a b c := by
  obtain ⟨v,e,r,⟨eb,ez,eh,hr⟩,hv,hc⟩ := h
  obtain ⟨hb,hz,hh,sx,sy,sz⟩ := hc
  obtain ⟨hx,hy,hw⟩ := hr (by unfold ProofRow.cols;rw [hz];rfl)
  rw [hb] at eb
  rw [hz] at ez
  rw [hh] at eh
  refine ⟨v,e,⟨eb,ez,eh⟩,hv,?_,?_,?_⟩
  · rw [hx,sx]
    cases a
    · rfl
    change decoded (triple u) 384 = _
    rw [decoded,normal]
    change baseH u * (triple u).X * 1 * 1 = _
    rw [mul_one,mul_one];rfl
  · rw [hy,sy]
    cases b
    · rfl
    change decoded (triple u) 640 = _
    rw [decoded,normal]
    change baseH u * 1 * (triple u).Y * 1 = _
    rw [mul_one,mul_one];rfl
  rw [hw,sz]
  cases c
  · rfl
  change decoded (triple u) 1152 = _
  rw [decoded,normal]
  change baseH u * 1 * 1 * (triple u).Z = _
  rw [mul_one,mul_one];rfl

theorem elementary_of_list (h : ∀ u, Checklist u.1.s (fun _ => Can f u)) : Elementary f := by
  refine ⟨⟨?_⟩,⟨?_⟩,⟨?_⟩,⟨?_,?_⟩,⟨?_⟩⟩
  · intro u
    obtain ⟨a,b,c,d,e,_⟩ := decoded_words u
    obtain ⟨ha,hb,hc,hd,he⟩ := (h u).1
    dsimp only
    rw [← a,← b,← c,← d,← e]
    exact ⟨ha.frame (by decide),hb.frame (by decide),hc.frame (by decide),
      hd.frame (by decide),he.frame (by decide)⟩
  · intro u
    obtain ⟨_,_,_,_,_,a,b,c,d,e⟩ := decoded_words u
    obtain ⟨ha,hb,hc,hd,he⟩ := (h u).2.1
    dsimp only
    rw [← a,← b,← c,← d,← e]
    exact ⟨ha.any,hb.any,hc.any,hd.any,he.frame (by decide)⟩
  · intro u l m n hl
    by_cases hn : (l || m || n) = true
    · rw [← decoded_outer]
      exact ((h u).2.2.1 l m n hn hl).any
    simp at hn
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hn
    simp [tail,tailWord]
    exact ⟨_,u,home u,rfl⟩
  · intro u hu
    obtain ⟨a,b⟩ := (h u).2.2.2.1 hu
    exact ⟨a.shear,b.shear⟩
  · intro u hu
    obtain ⟨a,b⟩ := (h u).2.2.2.2.1 hu
    exact ⟨a.shear,b.shear⟩
  intro u hu
  obtain ⟨a,b,c⟩ := (h u).2.2.2.2.2 hu
  exact ⟨Can.flip a,Can.flip b,Can.flip c⟩

#print axioms elementary_of_list
end Steps
end Gruppen2048.Flat.V
