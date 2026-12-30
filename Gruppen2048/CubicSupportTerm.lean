module

public import Gruppen2048.CubicSupportScore

/-! Auswertung eines Summanden durch einen einzigen Rang. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Layers Layers.Model Pairing Wide

variable {d e k m : ℕ} {s : Family d e} {ps : Places}

/-- Die beiden Koordinaten eines Codes bezüglich des Paares `p`. -/
def zcode (p : ℕ × ℕ) (w : ℕ) : ℕ :=
  if w = p.1 then 1 else if w = p.2 then 2 else if w = p.1 ^^^ p.2 then 3 else 0

theorem zcode_lt (p : ℕ × ℕ) (w : ℕ) : zcode p w < 4 := by
  unfold zcode; split_ifs <;> decide

theorem form_zcode (p : ℕ × ℕ) (w : ℕ) (h : zcode p w ≠ 0) :
    form k w = unpack 2 (zcode p w) 0 • form k p.1 + unpack 2 (zcode p w) 1 • form k p.2 := by
  have h1 : unpack 2 1 0 = 1 ∧ unpack 2 1 1 = 0 := by decide
  have h2 : unpack 2 2 0 = 0 ∧ unpack 2 2 1 = 1 := by decide
  have h3 : unpack 2 3 0 = 1 ∧ unpack 2 3 1 = 1 := by decide
  unfold zcode at h ⊢
  split_ifs at h ⊢ with g1 g2 g3
  · rw [h1.1,h1.2,g1]; simp
  · rw [h2.1,h2.2,g2]; simp
  · rw [h3.1,h3.2,g3,form_xor]; simp
  · exact absurd rfl h

theorem zcode_ne {p : ℕ × ℕ} {w : ℕ} (h : w = p.1 ∨ w = p.2 ∨ w = p.1 ^^^ p.2) :
    zcode p w ≠ 0 := by
  unfold zcode
  split_ifs with g1 g2 g3
  · decide
  · decide
  · decide
  · exact absurd h (by simp [g1,g2,g3])

/-- Spalten der Matrix mit den Zeilen `u` und `v`. -/
def flip2 (u v : ℕ) : List ℕ := [u % 2 + 2 * (v % 2),u / 2 + 2 * (v / 2)]

/-- Die Spalten des Quotienten zu einem Codepaar. -/
def quotCols (k : ℕ) (p : ℕ × ℕ) : List ℕ :=
  (List.range k).map fun i => (p.1 >>> i) % 2 + 2 * ((p.2 >>> i) % 2)

theorem two_bits (x y : ℕ) : unpack 2 (x % 2 + 2 * (y % 2)) = ![unpack 1 x 0,unpack 1 y 0] := by
  have h (a b : Fin 2) : unpack 2 (a.val + 2 * b.val) = ![unpack 1 a.val 0,unpack 1 b.val 0] := by
    revert a b; decide
  have g (z : ℕ) : unpack 1 (z % 2) 0 = unpack 1 z 0 := congrFun (mod_unpacked 1 z) 0
  rw [← g x,← g y]
  exact h ⟨x % 2,Nat.mod_lt _ (by decide)⟩ ⟨y % 2,Nat.mod_lt _ (by decide)⟩

theorem quotCols_ok (p : ℕ × ℕ) (x : ℕ) :
    unpack 2 (applyBits (quotCols k p) x) = Universal.quot k p (unpack k x) := by
  rw [unpack_applyBits (n := k) (by simp [quotCols])]
  have hu (i : Fin k) : unpack 2 (quotCols k p)[i.val]! = Universal.quot k p (unit i) := by
    have hi : i.val < (List.range k).length := by simp
    rw [quotCols,map_bang _ hi,show (List.range k)[i.val]! = i.val by simp,two_bits]
    have hb (z : ℕ) : unpack 1 (z >>> i.val) 0 = unpack k z i := by
      simp [unpack,Nat.testBit_shiftRight]
    rw [hb,hb]
    funext j
    have h0 : ![unpack k p.1 i,unpack k p.2 i] j = ![form k p.1,form k p.2] j (unit i) := by
      fin_cases j
      · exact (formMap_unit (unpack k p.1) i).symm
      · exact (formMap_unit (unpack k p.2) i).symm
    exact h0
  simp only [hu,← map_smul,← map_sum]
  rw [vec_units]

/-- Ein Basiswechsel samt seiner Wirkung auf den Codes. -/
structure Moved (T : Universal s k) (R : First d) (ys : List ℕ) : Prop where
  data : ∃ (Q : First e) (Y : First k), (∀ x, Q (quad s x) = quad s (R x)) ∧
    (∀ v, Y (T.S v) = T.S (Q v)) ∧ (∀ x v, Y (T.B x v) = T.B (R x) (Q v)) ∧
    ∀ w < 2^k, applyBits ys w < 2^k ∧ (form k w).comp Y.toLinearMap = form k (applyBits ys w)

def value (d e m : ℕ) (ps : Places) (rs ss : List ℕ) (bs : List (List ℕ)) (gs : List ℕ)
    (k : ℕ) (ys : List ℕ) (p : ℕ × ℕ) : ℕ :=
  let u := zcode p (applyBits ys p.1)
  let v := zcode p (applyBits ys p.2)
  if u = 0 ∨ v = 0 then 0 else
    linearValue (2*m) (systemWords d e 2 m ps rs (ss.map (applyBits (quotCols k p)))
      (bs.map (List.map (applyBits (quotCols k p)))) gs (flip2 u v))

theorem quot_onto {p : ℕ × ℕ} (hp : p ∈ planeList k) :
    Function.Surjective (Universal.quot k p) := by
  rw [← LinearMap.range_eq_top]
  by_contra hn
  obtain ⟨f,hf,hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  exact hf (Universal.quot_dual_injective hp (LinearMap.ext fun v => hle ⟨v,rfl⟩))

theorem flip2_get (u v : ℕ) (hu : u < 4) (hv : v < 4) (j : Fin 2) :
    unpack 2 (flip2 u v)[j.val]! = ![unpack 2 u j,unpack 2 v j] := by
  have h : ∀ (u v : Fin 4) (j i : Fin 2),
      unpack 2 (flip2 u.val v.val)[j.val]! i = ![unpack 2 u.val j,unpack 2 v.val j] i := by
    decide
  exact funext (h ⟨u,hu⟩ ⟨v,hv⟩ j)

theorem flip2_bound (u v : ℕ) (hu : u < 4) (hv : v < 4) : ∀ x ∈ flip2 u v, x < 2^2 := by
  intro x hx
  simp only [flip2,List.mem_cons,List.not_mem_nil,or_false] at hx
  omega

variable (T : Universal s k)

theorem score_model {p : ℕ × ℕ} (hp : p ∈ planeList k) (hg : GoodPlaces d m ps)
    {rs ss gs ys : List ℕ} {bs : List (List ℕ)} (hr : SolveRows hg s rs)
    (hsl : ss.length = e) (hbl : bs.length = d) (hbe : ∀ x ∈ bs, x.length = e)
    (hS : ∀ j : Fin e, T.S (unit j) = unpack k ss[j.val]!)
    (hB : ∀ (l : Fin d) (j : Fin e), T.B (unit l) (unit j) = unpack k (bs[l.val]!)[j.val]!)
    {t : Vec d → Vec d → Carrier T.S} (u : (standardLayers T.S).Law T.B t) (hu : Over u s)
    {R : First d} (hR : R ∈ fixer u s) (hd : DualColumns R gs) (hm : Moved T R ys) :
    score (T.model hp) R = value d e m ps rs ss bs gs k ys p := by
  obtain ⟨Q,Y,hq,hYS,hYB,hy⟩ := hm.data
  obtain ⟨ha,hb,h0,h1,_⟩ := mem_planeList.mp hp
  have hs : (T.model hp).s = s := rfl
  have hya := hy p.1 ha
  have hyb := hy p.2 hb
  -- Jeder Lift bestimmt die Matrix der letzten Schicht.
  have lift (Z : First 2) (hz : ∀ v, Z (Universal.quot k p v) = Universal.quot k p (Y v)) :
      zcode p (applyBits ys p.1) ≠ 0 ∧ zcode p (applyBits ys p.2) ≠ 0 := by
    have key (i : Fin 2) (w : ℕ) (hw : w < 2^k) (hwi : form k w = (LinearMap.proj i).comp (Universal.quot k p))
        (hy' : applyBits ys w < 2^k ∧ (form k w).comp Y.toLinearMap = form k (applyBits ys w)) :
        applyBits ys w = 0 ∨ zcode p (applyBits ys w) ≠ 0 := by
      have h2 : form k (applyBits ys w) =
          ((LinearMap.proj i : Module.Dual F (Vec 2)).comp Z.toLinearMap).comp (Universal.quot k p) := by
        rw [← hy'.2,hwi]
        exact LinearMap.ext fun v => congrFun (hz v).symm i
      rw [Universal.quot_dual] at h2
      generalize ((LinearMap.proj i : Module.Dual F (Vec 2)).comp Z.toLinearMap) (unit 0) = c at h2
      generalize ((LinearMap.proj i : Module.Dual F (Vec 2)).comp Z.toLinearMap) (unit 1) = c' at h2
      rcases scalar_cases c with rfl | rfl <;> rcases scalar_cases c' with rfl | rfl
      · left
        rw [zero_smul,zero_smul,add_zero] at h2
        exact form_inj hy'.1 (Nat.two_pow_pos _) (h2.trans form_zero.symm)
      · right
        rw [zero_smul,one_smul,zero_add] at h2
        exact zcode_ne (Or.inr (Or.inl (form_inj hy'.1 hb h2)))
      · right
        rw [zero_smul,one_smul,add_zero] at h2
        exact zcode_ne (Or.inl (form_inj hy'.1 ha h2))
      · right
        rw [one_smul,one_smul,← form_xor] at h2
        exact zcode_ne (Or.inr (Or.inr (form_inj hy'.1 (Nat.xor_lt_two_pow ha hb) h2)))
    have nz (w : ℕ) (hw : w < 2^k) (hw0 : w ≠ 0)
        (hy' : applyBits ys w < 2^k ∧ (form k w).comp Y.toLinearMap = form k (applyBits ys w)) :
        applyBits ys w ≠ 0 := by
      intro hz0
      rw [hz0,form_zero] at hy'
      refine hw0 (form_inj hw (Nat.two_pow_pos _) (LinearMap.ext fun v => ?_))
      have := LinearMap.congr_fun hy'.2 (Y.symm v)
      rw [form_zero]
      simpa using this
    exact ⟨(key 0 p.1 ha rfl hya).resolve_left (nz _ ha h0.ne' hya),
      (key 1 p.2 hb rfl hyb).resolve_left (nz _ hb (h0.trans h1).ne' hyb)⟩
  unfold value
  dsimp only
  split_ifs with hz
  · refine score_zero _ _ ?_
    rintro ⟨g,hgR⟩
    obtain ⟨⟨P,Q',Z⟩,hq'⟩ := g
    change (T.model hp).Admits (T.model hp) (P,Q',Z) at hq'
    change P = R at hgR
    subst hgR
    have hQ := middle_match_unique s s P Q Q' hq hq'.quad_eq
    subst hQ
    have hzz : Z.toLinearMap.comp (Universal.quot k p) =
        (Universal.quot k p).comp Y.toLinearMap := by
      apply solve_values_ext T.full
      · intro v
        have h2 : Z (Universal.quot k p (T.S v)) = Universal.quot k p (T.S (Q v)) := hq'.square_eq v
        change Z (Universal.quot k p (T.S v)) = Universal.quot k p (Y (T.S v))
        rw [h2,hYS]
      · intro x v
        have h2 : Z (Universal.quot k p (T.B x v)) = Universal.quot k p (T.B (P x) (Q v)) :=
          hq'.action_eq x v
        change Z (Universal.quot k p (T.B x v)) = Universal.quot k p (Y (T.B x v))
        rw [h2,hYB]
    obtain ⟨g0,g1⟩ := lift Z (fun v => LinearMap.congr_fun hzz v)
    exact hz.elim g0 g1
  · rw [not_or] at hz
    obtain ⟨n0,n1⟩ := hz
    let c := zcode p (applyBits ys p.1)
    let c' := zcode p (applyBits ys p.2)
    let Z0 : Vec 2 →ₗ[F] Vec 2 := liftCombine fun j => unpack 2 (flip2 c c')[j.val]!
    have hz0 (v : Vec k) : Z0 (Universal.quot k p v) = Universal.quot k p (Y v) := by
      have e0 := LinearMap.congr_fun ((hya.2).trans (form_zcode (k := k) p _ n0)) v
      have e1 := LinearMap.congr_fun ((hyb.2).trans (form_zcode (k := k) p _ n1)) v
      change (∑ j, Universal.quot k p v j • unpack 2 (flip2 c c')[j.val]!) = _
      simp only [flip2_get c c' (zcode_lt _ _) (zcode_lt _ _),Fin.sum_univ_two]
      funext i
      fin_cases i
      · refine Eq.trans ?_ e0.symm
        simp [Universal.quot,mul_comm,c]
      · refine Eq.trans ?_ e1.symm
        simp [Universal.quot,mul_comm,c']
    have hso : Function.Surjective Z0 := by
      intro w
      obtain ⟨v,rfl⟩ := quot_onto hp w
      obtain ⟨v',rfl⟩ := Y.surjective v
      exact ⟨_,hz0 v'⟩
    let Z : First 2 := LinearEquiv.ofBijective Z0 ⟨Finite.injective_iff_surjective.mpr hso,hso⟩
    have hZ (v : Vec 2) : Z v = Z0 v := rfl
    have had : (T.model hp).Admits (T.model hp) (R,Q,Z) := by
      refine ⟨hq,fun v => ?_,fun x v => ?_⟩
      · change Z (Universal.quot k p (T.S v)) = Universal.quot k p (T.S (Q v))
        rw [hZ,hz0,hYS]
      · change Z (Universal.quot k p (T.B x v)) = Universal.quot k p (T.B (R x) (Q v))
        rw [hZ,hz0,hYB]
    let g : (T.model hp).stabilizer := ⟨(R,Q,Z),had⟩
    have hfix := fixed_of_fixer (p := Universal.quot k p) (T.model hp) hs T.full
      (fun _ => rfl) (fun _ _ => rfl) u hu g hR
    have hsc : SolutionColumns (T.model hp) (ss.map (applyBits (quotCols k p)))
        (bs.map (List.map (applyBits (quotCols k p)))) := by
      constructor
      · intro j
        rw [map_bang _ (lt_of_lt_of_eq j.isLt hsl.symm),quotCols_ok,← hS]
        rfl
      · intro l j
        have hl : l.val < bs.length := lt_of_lt_of_eq l.isLt hbl.symm
        have hin : (bs[l.val]!).length = e := by
          rw [getElem!_pos bs l.val hl]
          exact hbe _ (List.getElem_mem hl)
        rw [map_bang _ hl,map_bang _ (lt_of_lt_of_eq j.isLt hin.symm),quotCols_ok,← hB]
        rfl
    have henc : Encodes Z (flip2 c c') :=
      ⟨rfl,flip2_bound _ _ (zcode_lt _ _) (zcode_lt _ _),fun i => by
        rw [hZ,Interval.unit_single_id]
        exact liftCombine_single _ _⟩
    exact (score_eq (T.model hp) g).trans (term_words_fixed g hg hr hsc hd henc hfix)

#print axioms score_model

end Gruppen2048.Binary.Third.Support
