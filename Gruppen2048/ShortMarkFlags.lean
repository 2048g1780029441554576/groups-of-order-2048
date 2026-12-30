module
public import Gruppen2048.ShortMarkStd

/-! Die letzte Gerade wird durch Verdopplungen oder Bewegungen erzeugt. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC ShortNextForms
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q : Type} [Group Q] {i : ℕ} {s : Bool} {xs : List Q} {π : Q →* TopV}

theorem generate_z (hπ : xs.map π = dirs) (hi : 0 < i) (hi' : i < 128) (hs : i.testBit 6 = s) :
    (∃ b, zV s = b+b) ∨ ∃ x b, zV s = action π s i x b - b := by
  cases s
  · have key : ∀ n : Fin 128, 0 < n.val → n.val.testBit 6 = false →
        ∃ j : Fin 3, n.val.testBit (3+j.val) = true ∨ n.val.testBit j.val = true := by decide +kernel
    obtain ⟨j,hj⟩ := key ⟨i,hi'⟩ hi hs
    have hl : j.val < xs.length := by rw [lenDirs hπ]; omega
    right
    refine ⟨xs[j.val],?_⟩
    have h (b : Bool) : bit b 0 = 0 := by cases b <;> rfl
    rcases hj with hj | hj
    · refine ⟨xV false,?_⟩
      rw [std_at hπ false i _ hl j.isLt,add_sub_cancel_left,show Y (xV false) = 0 from rfl,h,add_zero,hj]
      rfl
    · refine ⟨yV false,?_⟩
      rw [std_at hπ false i _ hl j.isLt,add_sub_cancel_left,show X (yV false) = 0 from rfl,h,zero_add,hj]
      rfl
  · exact .inl ⟨xV true,by decide +kernel⟩

theorem flagV (hπ : xs.map π = dirs) (hi : 0 < i) (hi' : i < 128) (hs : i.testBit 6 = s) :
    ShortNextRank.Flags (action π s i) (fstV s) (sndV s) := by
  refine ⟨fun x y => ⟨v s x y 0,rfl,rfl⟩,?_,?_,?_,?_⟩
  · intro x a
    exact add_zero (X a)
  · intro x a
    exact add_zero (Y a)
  · intro z hz hz'
    change X z = 0 at hz
    change Y z = 0 at hz'
    constructor
    · rw [doubles,hz,show bit s 0 = 0 by cases s <;> rfl,map_zero]
    · intro x
      rw [action_apply,hz,hz']
      simp
  · intro z hz hz'
    obtain ⟨t,rfl⟩ := (lowV_ker _).mp ⟨hz,hz'⟩
    rcases bin t with rfl | rfl
    · exact .inl ⟨0,by simp⟩
    · exact generate_z hπ hi hi' hs

def modelV (hπ : xs.map π = dirs) (hi : 0 < i) (hi' : i < 128) (hs : i.testBit 6 = s) :
    Model (action π s i) (fstV s) (sndV s) :=
  ⟨flagV hπ hi hi' hs,lowV s,lowV_inj,lowV_ker,s,doubles⟩

theorem fixed_z {j : ℕ} (hπ : xs.map π = dirs) (hi : 0 < i) (hi' : i < 128) (hs : i.testBit 6 = s)
    (α : Q ≃* Q) (β : AddAut (V s))
    (h : ∀ x a, β (action π s i x a) = action π s j (α x) (β a)) : β (zV s) = zV s := by
  have hex : ∃ t, β (zV s) = lowV s t := by
    rcases generate_z hπ hi hi' hs with ⟨b,hb⟩ | ⟨x,b,hb⟩
    · rw [hb,map_add,doubles]; exact ⟨_,rfl⟩
    · rw [hb,map_sub,h,action_apply,add_sub_cancel_left]; exact ⟨_,rfl⟩
  obtain ⟨t,ht⟩ := hex
  rcases bin t with rfl | rfl
  · rw [map_zero,← map_zero β] at ht
    have := β.injective ht
    exact False.elim ((by decide +kernel : (1:ZMod 2) ≠ 0) (congrArg Z this))
  · exact ht

theorem split_type {t : Bool} (β : V s ≃+ V t) : s = t := by
  have key (u : Bool) : (∀ a : V u, a+a=0) ↔ u = false := by cases u <;> decide +kernel
  have he : s = false ↔ t = false := by
    rw [← key,← key]
    constructor
    · rintro h a
      obtain ⟨b,rfl⟩ := β.surjective a
      rw [← map_add,h,map_zero]
    · intro h a
      apply β.injective
      rw [map_add,h,map_zero]
  cases s <;> cases t <;> simp_all

#print axioms flagV
#print axioms fixed_z
#print axioms split_type
end Gruppen2048.Fifth.ShortMark
