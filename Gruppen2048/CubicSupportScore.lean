module

public import Gruppen2048.CubicSupportPlanes
public import Gruppen2048.CubicSupportPush
public import Gruppen2048.CubicWideClasses
public import Gruppen2048.CubicWideEval

/-! Der Beitrag eines Basiswechsels als Summe über geordnete Codepaare. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Layers Layers.Model Pairing Wide

variable {d e k : ℕ}

instance solveGroup (s : Family d e) : AddCommGroup (solveSpace s) :=
  @Submodule.addCommGroup F (Scalars d e) _ Prod.instAddCommGroup _ (solveSpace s)

/-- Das zum Code `w` gehörige Funktional. -/
def formMap (k : ℕ) : Vec k →ₗ[F] Module.Dual F (Vec k) where
  toFun a := ∑ i, a i • (LinearMap.proj i : Module.Dual F (Vec k))
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem formMap_apply (a v : Vec k) : formMap k a v = ∑ i, a i * v i := by
  simp only [formMap,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul]

theorem formMap_unit (a : Vec k) (i : Fin k) : formMap k a (unit i) = a i := by
  rw [formMap_apply]; simp [unit]

theorem formMap_injective : Function.Injective (formMap k) := fun a b h =>
  funext fun i => by rw [← formMap_unit a,← formMap_unit b,h]

def form (k w : ℕ) : Module.Dual F (Vec k) := formMap k (unpack k w)

theorem form_xor (x y : ℕ) : form k (x ^^^ y) = form k x + form k y := by
  rw [form,unpack_xor,map_add]; rfl

theorem form_zero : form k 0 = 0 := by rw [form,unpack_zero,map_zero]

theorem form_inj {x y : ℕ} (hx : x < 2^k) (hy : y < 2^k) (h : form k x = form k y) : x = y :=
  congrArg Fin.val ((unpack_bijective k).injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩)
    (formMap_injective h))

structure Universal (s : Family d e) (k : ℕ) where
  S : Vec e →ₗ[F] Vec k
  B : ActionData d e k
  ok : Compatible s S B
  full : Full S B
  dim : Module.finrank F (solveSpace s) = k

namespace Universal

variable {s : Family d e} (T : Universal s k)

theorem equiv_exists : ∃ E : Vec k ≃ₗ[F] solveSpace s,
    ∀ a, E a = solveMap T.ok (formMap k a) := by
  let f : Vec k →ₗ[F] solveSpace s := (solveMap T.ok).comp (formMap k)
  have hf : Function.Injective f := (solveMap_injective T.ok T.full).comp formMap_injective
  have hd : Module.finrank F (Vec k) = Module.finrank F (solveSpace s) := by
    rw [T.dim,Interval.finrank_vec_frames]
  let E := LinearEquiv.ofInjectiveOfFinrankEq f hf hd
  have hE : ∀ a, E a = f a := fun a => LinearEquiv.coe_ofInjectiveOfFinrankEq f hf hd ▸ rfl
  exact ⟨E,hE⟩

noncomputable def codes : Vec k ≃ₗ[F] solveSpace s := T.equiv_exists.choose

theorem codes_eq (w : ℕ) : vec T.codes w = solveMap T.ok (form k w) :=
  T.equiv_exists.choose_spec _

/-- Der Quotient der universellen letzten Schicht zu zwei Funktionalen. -/
def quot (k : ℕ) (p : ℕ × ℕ) : Vec k →ₗ[F] Vec 2 :=
  LinearMap.pi ![form k p.1,form k p.2]

def quotB (p : ℕ × ℕ) : ActionData d e 2 where
  toFun x := (quot k p).comp (T.B x)
  map_add' x y := by rw [map_add,LinearMap.comp_add]
  map_smul' c x := by rw [map_smul,LinearMap.comp_smul,RingHom.id_apply]

theorem quot_ok (p : ℕ × ℕ) : Compatible s ((quot k p).comp T.S) (T.quotB p) := by
  intro x y
  have hh := congrArg (quot k p) (T.ok x y)
  rw [(quot k p).map_add,(quot k p).map_add,map_zero] at hh
  exact hh

theorem quot_dual (f : Module.Dual F (Vec 2)) (p : ℕ × ℕ) :
    f.comp (quot k p) = f (unit 0) • form k p.1 + f (unit 1) • form k p.2 := by
  refine LinearMap.ext fun v => ?_
  have hv : quot k p v = form k p.1 v • unit 0 + form k p.2 v • unit 1 := by
    funext i
    fin_cases i <;> simp [quot,unit]
  change f (quot k p v) = _
  rw [hv,map_add,map_smul,map_smul]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm]

theorem quot_dual_injective {p : ℕ × ℕ} (hp : p ∈ planeList k) {f : Module.Dual F (Vec 2)}
    (hf : f.comp (quot k p) = 0) : f = 0 := by
  obtain ⟨ha,hb,h0,h1,_⟩ := mem_planeList.mp hp
  rw [quot_dual] at hf
  have hz := Nat.two_pow_pos k
  have key : f (unit 0) = 0 ∧ f (unit 1) = 0 := by
    rcases scalar_cases (f (unit 0)) with h | h <;> rcases scalar_cases (f (unit 1)) with g | g
    · exact ⟨h,g⟩
    · rw [h,g,zero_smul,one_smul,zero_add] at hf
      exact absurd (form_inj hb hz (hf.trans form_zero.symm)) (h0.trans h1).ne'
    · rw [h,g,zero_smul,one_smul,add_zero] at hf
      exact absurd (form_inj ha hz (hf.trans form_zero.symm)) h0.ne'
    · rw [h,g,one_smul,one_smul,← form_xor] at hf
      have := xor_zero_eq (form_inj (Nat.xor_lt_two_pow ha hb) hz (hf.trans form_zero.symm))
      omega
  refine LinearMap.ext fun v => ?_
  have hv : v = v 0 • unit 0 + v 1 • unit 1 := by
    funext i
    fin_cases i <;> simp [unit]
  rw [hv,map_add,map_smul,map_smul,key.1,key.2]
  simp

theorem quot_full {p : ℕ × ℕ} (hp : p ∈ planeList k) :
    Full ((quot k p).comp T.S) (T.quotB p) := by
  rw [full_iff_solve,injective_iff_map_eq_zero]
  intro f hf
  refine quot_dual_injective hp ?_
  refine (injective_iff_map_eq_zero _).mp ((full_iff_solve T.S T.B).mp T.full) _ ?_
  exact hf

def pairAt {p : ℕ × ℕ} (hp : p ∈ planeList k) : SolvePairs s 2 :=
  ⟨((quot k p).comp T.S,T.quotB p),T.quot_ok p,T.quot_full hp⟩

theorem pairAt_range {p : ℕ × ℕ} (hp : p ∈ planeList k) :
    solveRange (T.pairAt hp) = planeOf T.codes p := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_)
    ((planeOf_rank _ hp).trans (solveRange_finrank _).symm)
  rintro v (rfl | rfl)
  · exact ⟨LinearMap.proj 0,by rw [codes_eq]; rfl⟩
  · exact ⟨LinearMap.proj 1,by rw [codes_eq]; rfl⟩

noncomputable def model {p : ℕ × ℕ} (hp : p ∈ planeList k) : Datum d e 2 := ofPair (T.pairAt hp)

open scoped Classical in
theorem parentScore_planes (P : parent s) : parentScore 2 P =
    ((planeList k).map fun p => if hp : p ∈ planeList k then score (T.model hp) P.val else 0).sum := by
  let := Fintype.ofFinite (Planes s 2)
  let f (U : Submodule F (solveSpace s)) : ℕ :=
    if hU : Module.finrank F U = 2 then score (datum ⟨U,hU⟩) P.val else 0
  have h1 : parentScore 2 P = ∑ U : Planes s 2, f U.val := by
    unfold parentScore
    exact Finset.sum_congr rfl fun U _ => by
      change _ = dite _ _ _
      rw [dite_eq_left U.property]
  rw [h1,sum_planes T.codes f]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [dite_eq_left hp]
  change (if hU : _ then _ else _) = _
  rw [dite_eq_left (planeOf_rank _ hp)]
  exact score_pair ⟨planeOf T.codes p,planeOf_rank _ hp⟩ (T.pairAt hp) (T.pairAt_range hp) P.val

end Universal

#print axioms Universal.parentScore_planes

end Gruppen2048.Binary.Third.Support
