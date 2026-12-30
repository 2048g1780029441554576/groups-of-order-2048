module
public import Gruppen2048.FlatSShifts

@[expose] public section
namespace Gruppen2048.Flat.S

open Binary
abbrev X := Vec 5
def bool (x : F) : Bool := decide (x ≠ 0)
def field (b : Bool) : F := if b then 1 else 0
@[simp] theorem to_bool (b : Bool) : bool (field b) = b := by cases b <;> simp [bool,field]
@[simp] theorem to_field (x : F) : field (bool x) = x := by
  rcases casesF x with rfl|rfl <;> simp [bool,field]
theorem bool_inj : Function.Injective bool := Function.LeftInverse.injective to_field

theorem bool_add (x y : F) : bool (x+y) = (bool x ^^ bool y) := by
  rcases casesF x with rfl|rfl <;> rcases casesF y with rfl|rfl <;> simp [bool,twice]
theorem bool_mul (x y : F) : bool (x*y) = (bool x && bool y) := by
  simp [bool,mul_eq_zero]

namespace Row
variable (c : Row)

def std (x : X) := tag c (bool (x 0)) (bool (x 1))

theorem std_full (a : U) : (∃ x, std c x = a) ↔ has c a = true := by
  constructor
  · rintro ⟨x,rfl⟩
    exact (basic _ _ _).2.2
  intro h
  refine ⟨fun i => if i = 0 then field (u0 c a) else field (u1 c a),?_⟩
  simp [std]
  exact beq_iff_eq.mp h

theorem std_ok : LabelsOk (atI c) (std c) := by
  obtain ⟨h0,hp,⟨j,hj⟩,_⟩ := tags c
  refine ⟨?_,?_,j,fun x => hj _ _⟩
  · simpa [std,bool] using h0
  intro x y
  simp only [std,Pi.add_apply,bool_add,hp]

theorem std_mark : ∃ x, B (std c x) = true := by
  obtain ⟨x,y,h⟩ := (tags c).2.2.2
  obtain ⟨v,hv⟩ := (std_full c (tag c x y)).mpr (basic _ _ _).2.2
  exact ⟨v,by rw [hv,h]⟩

def data (q : Factor.Coeff 5) : Data 5 := ⟨atI c,std c,std_ok c,std_mark c,q⟩

def Full (a : Data 5) := ∀ t, (∃ x, a.t x = t) ↔ has c t = true

theorem exists_row (a : Data 5) : ∃ c, allowed c a.i = true ∧ Full c a := by
  classical
  let f (t : U) := decide (∃ x, a.t x = t)
  have he (t : U) : (word f).val.testBit t.val = true ↔ ∃ x, a.t x = t := by
    rw [bit_word]; exact decide_eq_true_iff
  have hh : valid a.i (word f) := by
    obtain ⟨j,hj⟩ := a.ht.plane
    obtain ⟨x,hx⟩ := a.mark
    refine ⟨(he 0).mpr ⟨0,a.ht.zero⟩,⟨j,?_⟩,⟨a.t x,(he _).mpr ⟨x,rfl⟩,hx⟩,?_⟩
    · intro t h
      obtain ⟨y,rfl⟩ := (he _).mp h
      exact hj y
    intro t u ht hu
    obtain ⟨v,rfl⟩ := (he _).mp ht
    obtain ⟨w,rfl⟩ := (he _).mp hu
    exact (he _).mpr ⟨v+w,a.ht.plus _ _⟩
  obtain ⟨c,hc,hw⟩ := cover _ _ hh
  exact ⟨c,hc,fun t => by rw [← hw,he]⟩

theorem normal_row (a : Data 5) :
    ∃ (c : Row) (b : Data 5), b.i = atI c ∧ Full c b ∧ Nonempty (b.M ≃* a.M) := by
  obtain ⟨c,hi,hf⟩ := exists_row a
  obtain ⟨m,hm,hd⟩ := normalize c a.i hi
  obtain ⟨x,hx⟩ := (hf _).mpr hm
  obtain ⟨b,⟨h,hb,_⟩,g,_⟩ := a.perform m x hx
  exact ⟨c,b,h.trans hd,fun t => by rw [hb]; exact hf t,⟨g⟩⟩

structure Changed (a b : Data 5) : Prop where
  ih : allowed c b.i = true
  same : b.t = a.t
  delta : ∃ x y, (x = true → lin c = true) ∧ (y = true → mix c = true) ∧
    ∀ z, b.qval z = (a.qval z ^^ offset c b.i (a.t z) ^^ Row.delta c x y (a.t z))

variable {c} {a b k : Data 5}

theorem init (c : Row) (q : Factor.Coeff 5) : Changed c (data c q) (data c q) := by
  refine ⟨by simp [data,allowed],rfl,false,false,by simp,by simp,fun z => ?_⟩
  simp [data,offset,delta]

theorem step (h : Changed c a b) (hf : Full c a) {m : Move} (hm : b.Moves k m) :
    Changed c a k := by
  obtain ⟨hi,ht,⟨z,hz⟩,hq⟩ := hm
  have hy : has c (Y m) = true := (hf _).mp ⟨z,by rw [← h.same,hz]⟩
  obtain ⟨hd,x,y,hx,hy,hs⟩ := shifts c _ h.ih m hy
  obtain ⟨u,v,hu,hv,he⟩ := h.delta
  refine ⟨hi.symm ▸ hd,ht.trans h.same,u ^^ x,v ^^ y,?_,?_,fun w => ?_⟩
  · cases u <;> cases x <;> simp_all only [Bool.false_xor,Bool.xor_false,Bool.xor_self] <;> aesop
  · cases v <;> cases y <;> simp_all only [Bool.false_xor,Bool.xor_false,Bool.xor_self] <;> aesop
  rw [hq,he,h.same,hi,hs _ ((hf _).mp ⟨w,rfl⟩),← add_delta]
  generalize a.qval w = A
  generalize offset c b.i (a.t w) = D
  generalize offset c (dest b.i m) (a.t w) = E
  generalize delta c u v (a.t w) = F
  generalize delta c x y (a.t w) = H
  cases A <;> cases D <;> cases E <;> cases F <;> cases H <;> rfl

theorem standard_necessary {c b : Row} {q r : Factor.Coeff 5}
    (f : (data b r).M ≃* (data c q).M) :
    c = b ∧ ∃ (L : X ≃ₗ[F] X) (x y : Bool),
      (x = true → lin c = true) ∧ (y = true → mix c = true) ∧
      (∀ z, std b z = std c (L z)) ∧
      ∀ z, (data b r).qval z = ((data c q).qval (L z) ^^ delta c x y (std c (L z))) := by
  obtain ⟨l,u,hu,m,v,hv,n,w,hw,hi,L,hL,hq⟩ := Data.reduce f
  have hf : Full c (data c q) := std_full c
  have h := step (step (step (init c q) hf hu) hf hv) hf hw
  change atI b = w.i at hi
  have ht (x : X) : std b x = std c (L x) := (hL x).trans (congrFun h.same _)
  have he : c = b := by
    apply unique c b (hi.symm ▸ h.ih)
    intro a
    rw [Bool.eq_iff_iff,← std_full,← std_full]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,rfl⟩ := L.surjective x
      exact ⟨y,(ht y).trans hx⟩
    rintro ⟨y,hy⟩
    exact ⟨L y,(ht y).symm.trans hy⟩
  obtain ⟨x,y,hx,hy,hd⟩ := h.delta
  refine ⟨he,L,x,y,hx,hy,ht,fun z => ?_⟩
  rw [hq,hd,← hi,← he]
  simp [offset,data]

end Row
end Gruppen2048.Flat.S
