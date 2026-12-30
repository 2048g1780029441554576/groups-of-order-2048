module

public import Gruppen2048.FifthMods

/-! Labels: Paare von Charakteren des Kerns, ihre Bahnen unter Aut Q, und die Kette der fahnentreuen Paare zu einem Label. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext Descent State Fifth.Full

abbrev Z2 := Multiplicative (ZMod 2)

variable {Q : Type} [Group Q] {rs : Code} {xs : List Q}

/-! ### Charaktere -/

def dot : List (ZMod 2) → ℕ → ZMod 2
  | [],_ => 0
  | x::l,n => (if n.testBit 0 then x else 0) + dot l (n >>> 1)
def relB : Code → List (ZMod 2) → Bool
  | [],[] => true
  | r::rs,x::xs => relB rs xs && (decide (dot xs r.sq = 0) && decide (xs = r.images.map (dot xs)))
  | _,_ => false
def vals (p : ℕ) : List (ZMod 2) := (List.range 8).map fun i => bz (Nat.blt i 4 && p.testBit i)
def relAll (rs : Code) : Bool := (List.range 16).all fun p => relB rs (vals p)

theorem dot_word : ∀ (l : List (ZMod 2)) (n : ℕ), PC.word (l.map Multiplicative.ofAdd) n = Multiplicative.ofAdd (dot l n)
  | [],_ => rfl
  | x::l,n => by
    rw [List.map_cons,PC.word,dot,dot_word l]
    split
    · rw [ofAdd_add,mul_comm]
    · rw [zero_add]

theorem relB_rel : ∀ (rs : Code) (l : List (ZMod 2)), relB rs l = true → Relations rs (l.map Multiplicative.ofAdd)
  | [],[],_ => trivial
  | [],_::_,h => absurd h Bool.false_ne_true
  | _::_,[],h => absurd h Bool.false_ne_true
  | r::rs,x::l,h => by
    simp only [relB,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨relB_rel rs l h.1,?_,?_⟩
    · rw [dot_word,h.2.1,← ofAdd_nsmul]; congr 1; revert x; decide
    · have e : ∀ y : Z2, Multiplicative.ofAdd x * y * (Multiplicative.ofAdd x)⁻¹ = y := fun y => by rw [mul_comm (Multiplicative.ofAdd x) y,mul_inv_cancel_right]
      simp only [List.map_map]
      have h1 := congrArg (List.map Multiplicative.ofAdd) h.2.2
      rw [List.map_map] at h1
      refine Eq.trans (List.map_congr_left fun y _ => e _) (h1.trans (List.map_congr_left fun n _ => ?_))
      exact (dot_word l n).symm

theorem vals_mod (p : ℕ) : vals (p%16) = vals p := by
  refine List.map_congr_left fun i _ => ?_
  by_cases h : i < 4
  · rw [show 16 = 2^4 from rfl,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and]
  · have : Nat.blt i 4 = false := by rw [← Bool.not_eq_true,Nat.blt_eq]; exact h
    rw [this]; rfl

/-- Charakter mit x_i ↦ Bit i von p für i < 4. -/
noncomputable def chi (hp : PC.Presents rs xs) (hr : relAll rs = true) (p : ℕ) : Q →* Z2 :=
  hp.lift (relB_rel rs (vals p) (by rw [← vals_mod]; exact List.all_eq_true.mp hr _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))))

/-- Wert als Zahlrechnung. -/
def par (p n : ℕ) : Bool := (p.testBit 0 && n.testBit 0) ^^ (p.testBit 1 && n.testBit 1) ^^ (p.testBit 2 && n.testBit 2) ^^ (p.testBit 3 && n.testBit 3)

section
variable (hp : PC.Presents rs xs) (hr : relAll rs = true)

theorem chi_word (p n : ℕ) : (chi hp hr p (PC.word xs n)).toAdd = bz (par p n) := by
  rw [chi,hp.lift_word,dot_word]
  change dot (vals p) n = _
  simp only [vals,show List.range 8 = [0,1,2,3,4,5,6,7] from rfl,List.map_cons,List.map_nil,dot,← Nat.shiftRight_add,Nat.testBit_shiftRight,par]
  simp only [show Nat.blt 0 4 = true from rfl,show Nat.blt 1 4 = true from rfl,show Nat.blt 2 4 = true from rfl,show Nat.blt 3 4 = true from rfl,
    show Nat.blt 4 4 = false from rfl,show Nat.blt 5 4 = false from rfl,show Nat.blt 6 4 = false from rfl,show Nat.blt 7 4 = false from rfl,Bool.true_and,Bool.false_and,Nat.add_zero,Nat.reduceAdd]
  generalize p.testBit 0 = a0; generalize p.testBit 1 = a1; generalize p.testBit 2 = a2; generalize p.testBit 3 = a3
  generalize n.testBit 0 = b0; generalize n.testBit 1 = b1; generalize n.testBit 2 = b2; generalize n.testBit 3 = b3
  have z : bz false = 0 := rfl
  simp only [z,ite_self,add_zero]
  revert a0 a1 a2 a3 b0 b1 b2 b3; decide

/-- Jeder Charakter ist einer davon. -/
theorem chi_all (hx : rs.length = 8) (hS : series Q 1 = lastGens xs 4) (χ : Q →* Z2) : ∃ p < 16, χ = chi hp hr p := by
  have hl := Relations.length hp.rels
  let b (i : ℕ) : Bool := decide ((χ (PC.word xs (2^i))).toAdd = 1)
  let p := bits [b 0,b 1,b 2,b 3]
  have hp4 (i : ℕ) (hi : i < 4) : p.testBit i = b i := by
    rw [bits_test]
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals rfl
  refine ⟨p%16,Nat.mod_lt _ (by decide),hp.hom_ext_getElem fun i hi => ?_⟩
  rw [← PC.word_single xs i hi]
  have hb : ∀ y : ZMod 2, bz (decide (y = 1)) = y := by decide
  apply Multiplicative.toAdd.injective
  rw [chi_word]
  have hm (j : ℕ) (hj : j < 4) : (p%16).testBit j = b j := by
    rw [show 16 = 2^4 from rfl,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,hp4 j hj]
  rcases Nat.lt_or_ge i 4 with h4 | h4
  · have : par (p%16) (2^i) = b i := by
      simp only [par,hm 0 (by decide),hm 1 (by decide),hm 2 (by decide),hm 3 (by decide),Nat.testBit_two_pow]
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals simp
    rw [this]; exact (hb _).symm
  · have : par (p%16) (2^i) = false := by
      simp only [par,Nat.testBit_two_pow]
      have e (j : ℕ) (hj : j < 4) : decide (i = j) = false := by rw [decide_eq_false_iff_not]; omega
      rw [e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide)]; simp
    rw [this]
    have hin : PC.word xs (2^i) ∈ series Q 1 := by
      rw [hS]
      refine last_word xs 4 (by omega) ?_
      exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 h4)
    have h1 : series Q 1 ≤ χ.ker := by
      rw [series_one_eq]
      refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨y,rfl⟩
      change χ (y^2) = 1
      rw [map_pow]; generalize χ y = w; revert w; decide
    have : χ (PC.word xs (2^i)) = 1 := h1 hin
    rw [this]; rfl

/-! ### Labels und Wirkung von Aut Q -/

abbrev Fn (Q : Type) := Q → ZMod 2 × ZMod 2
/-- Menge von Labelfunktionen. -/
def Lab (Q : Type) := Fn Q → Prop

instance : MulAction (Q ≃* Q) (Lab Q) where
  smul g S := fun f => S fun x => f (g x)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem lab_smul (g : Q ≃* Q) (S : Lab Q) (f : Fn Q) : (g • S) f = S fun x => f (g x) := rfl
theorem lab_ext {S T : Lab Q} (h : ∀ f, S f ↔ T f) : S = T := funext fun f => propext (h f)

noncomputable def fn (y : ℕ) : Fn Q := fun x => ((chi hp hr (y%16) x).toAdd,(chi hp hr (y/16%16) x).toAdd)
def twist (f : Fn Q) : Fn Q := fun x => ((f x).1,(f x).2+(f x).1)
def lab (tw : Bool) (y : ℕ) : Lab Q := fun f => f = fn hp hr y ∨ (tw = true ∧ f = twist (fn hp hr y))

/-- Zurückziehen eines Charakters, e = Codes von g⁻¹(x_i). -/
def pull (e : List ℕ) (p : ℕ) : ℕ := bits [par p (e.getD 0 0),par p (e.getD 1 0),par p (e.getD 2 0),par p (e.getD 3 0)]
def move (e : List ℕ) (y : ℕ) : ℕ := pull e (y%16) + 16*pull e (y/16%16)
def twn (y : ℕ) : ℕ := y%16 + 16*((y/16%16) ^^^ (y%16))
def canon (tw : Bool) (y : ℕ) : ℕ := bif tw then Nat.min y (twn y) else y
def domB (tw : Bool) (y : ℕ) : Bool := Nat.blt y 256 && Nat.beq (canon tw y) y

theorem bits4 (a b c d : Bool) : bits [a,b,c,d] < 16 := by revert a b c d; decide

theorem pull_lt (e : List ℕ) (p : ℕ) : pull e p < 16 := bits4 _ _ _ _

theorem chi_pull {e : List ℕ} {g : Q ≃* Q} (h : Im xs e g) (hx : rs.length = 8) (hS : series Q 1 = lastGens xs 4) (p : ℕ) :
    chi hp hr (pull e p) = (chi hp hr p).comp g.symm.toMonoidHom := by
  have hl := Relations.length hp.rels
  obtain ⟨q,hq,h1⟩ := chi_all hp hr hx hS ((chi hp hr p).comp g.symm.toMonoidHom)
  rw [h1]; congr 1
  have key (i : ℕ) (hi : i < 4) : q.testBit i = par p (e.getD i 0) := by
    have h2 := congrArg (fun f : Q →* Z2 => (f (PC.word xs (2^i))).toAdd) h1
    change (chi hp hr p (g.symm (PC.word xs (2^i)))).toAdd = (chi hp hr q (PC.word xs (2^i))).toAdd at h2
    have h3 : g.symm (PC.word xs (2^i)) = PC.word xs (e.getD i 0) := by
      have hi' : i < xs.length := by omega
      have h5 := congrArg (fun l => l[i]?) h
      have hlen : i < e.length := by
        have := congrArg List.length h; simp only [List.length_map] at this; omega
      simp only [List.getElem?_map,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hlen,Option.map_some,Option.some.injEq] at h5
      rw [PC.word_single xs i hi',h5]; simp [List.getD_eq_getElem?_getD,hlen]
    rw [h3,chi_word,chi_word] at h2
    have h4 : par q (2^i) = q.testBit i := by
      simp only [par,Nat.testBit_two_pow]
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals simp
    rw [h4] at h2
    have inj : ∀ a b : Bool, bz a = bz b → a = b := by decide
    exact (inj _ _ h2).symm
  refine Nat.eq_of_testBit_eq fun i => ?_
  rcases Nat.lt_or_ge i 4 with h4 | h4
  · rw [key i h4,pull,bits_test]
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals rfl
  · have hb (n : ℕ) (hn : n < 16) : n.testBit i = false := Nat.testBit_lt_two_pow (hn.trans_le (by
      calc 16 = 2^4 := rfl
        _ ≤ 2^i := Nat.pow_le_pow_right two_pos h4))
    rw [hb _ (pull_lt e p),hb _ hq]

theorem fn_move {e : List ℕ} {g : Q ≃* Q} (h : Im xs e g) (hx : rs.length = 8) (hS : series Q 1 = lastGens xs 4) (y : ℕ) :
    fn hp hr (move e y) = fun x => fn hp hr y (g.symm x) := by
  have h1 := pull_lt e (y%16)
  have h2 := pull_lt e (y/16%16)
  have e1 : move e y % 16 = pull e (y%16) := by rw [move]; omega
  have e2 : move e y / 16 % 16 = pull e (y/16%16) := by rw [move]; omega
  funext x
  rw [fn,e1,e2,chi_pull hp hr h hx hS,chi_pull hp hr h hx hS]; rfl

theorem fn_inj {y y' : ℕ} (hy : y < 256) (hy' : y' < 256) (h : fn hp hr y = fn hp hr y') : y = y' := by
  have inj : ∀ a b : Bool, bz a = bz b → a = b := by decide
  have key (p p' : ℕ) (hq : p < 16) (hq' : p' < 16) (h : ∀ x, (chi hp hr p x).toAdd = (chi hp hr p' x).toAdd) : p = p' := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rcases Nat.lt_or_ge i 4 with h4 | h4
    · have := h (PC.word xs (2^i))
      rw [chi_word,chi_word] at this
      have := inj _ _ this
      simp only [par,Nat.testBit_two_pow] at this
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals simpa using this
    · have hb (n : ℕ) (hn : n < 16) : n.testBit i = false := Nat.testBit_lt_two_pow (hn.trans_le (by
        calc 16 = 2^4 := rfl
          _ ≤ 2^i := Nat.pow_le_pow_right two_pos h4))
      rw [hb _ hq,hb _ hq']
  have h1 := key (y%16) (y'%16) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) fun x => congrArg Prod.fst (congrFun h x)
  have h2 := key (y/16%16) (y'/16%16) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) fun x => congrArg Prod.snd (congrFun h x)
  omega

theorem twn_lt (y : ℕ) : twn y < 256 := by
  have : (y/16%16) ^^^ (y%16) < 2^4 := Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [twn]; omega

theorem fn_twn (y : ℕ) : fn hp hr (twn y) = twist (fn hp hr y) := by
  have h1 : (y/16%16) ^^^ (y%16) < 2^4 := Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have e1 : twn y % 16 = y%16 := by rw [twn]; omega
  have e2 : twn y / 16 % 16 = (y/16%16) ^^^ (y%16) := by rw [twn]; omega
  funext x
  obtain ⟨n,rfl⟩ := hp.exists_word_eq x
  simp only [fn,twist,e1,e2,chi_word]
  refine Prod.ext rfl ?_
  simp only [par,Nat.testBit_xor]
  generalize (y%16).testBit 0 = a0; generalize (y%16).testBit 1 = a1; generalize (y%16).testBit 2 = a2; generalize (y%16).testBit 3 = a3
  generalize (y/16%16).testBit 0 = c0; generalize (y/16%16).testBit 1 = c1; generalize (y/16%16).testBit 2 = c2; generalize (y/16%16).testBit 3 = c3
  generalize n.testBit 0 = b0; generalize n.testBit 1 = b1; generalize n.testBit 2 = b2; generalize n.testBit 3 = b3
  revert a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3; decide +kernel

theorem twist_twist (f : Fn Q) : twist (twist f) = f := by
  funext x; simp only [twist]; generalize f x = v; revert v; decide

theorem minOr (a b : ℕ) : Nat.min a b = a ∨ Nat.min a b = b := by
  rcases Nat.le_total a b with h | h
  · exact .inl (Nat.min_eq_left h)
  · exact .inr (Nat.min_eq_right h)

theorem lab_canon (tw : Bool) (y : ℕ) : lab hp hr tw (canon tw y) = lab hp hr tw y := by
  cases tw
  · rfl
  · rw [canon,cond_true]
    rcases minOr y (twn y) with e | e
    · rw [e]
    · rw [e]
      refine lab_ext fun f => ?_
      change (f = _ ∨ (_ ∧ f = _)) ↔ (f = _ ∨ (_ ∧ f = _))
      rw [fn_twn,twist_twist]
      simp only [true_and]; exact or_comm

theorem lab_inj {tw : Bool} {y y' : ℕ} (hy : domB tw y = true) (hy' : domB tw y' = true) (h : lab hp hr tw y = lab hp hr tw y') : y = y' := by
  simp only [domB,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at hy hy'
  have h1 : lab hp hr tw y' (fn hp hr y) := by rw [← h]; exact .inl rfl
  rcases h1 with h1 | ⟨ht,h1⟩
  · exact fn_inj hp hr hy.1 hy'.1 h1
  · subst ht
    rw [← fn_twn] at h1
    have e := fn_inj hp hr hy.1 (twn_lt _) h1
    have a := hy.2; have b := hy'.2
    have e' : y' = twn y := by
      refine fn_inj hp hr hy'.1 (twn_lt _) ?_
      rw [fn_twn,h1,fn_twn,twist_twist]
    rw [canon,cond_true,← e'] at a
    rw [canon,cond_true,← e] at b
    have := Nat.min_comm y y'
    exact a.symm.trans (this.trans b)

/-- Rechnen mit Labels. -/
noncomputable def labCalc (hx : rs.length = 8) (hS : series Q 1 = lastGens xs 4) {m : ℕ → ℕ → ℕ} (hm : Rule rs xs m) (tw : Bool) : Calc (List ℕ) (Q ≃* Q) (Lab Q) where
  mul := mulE m
  act e y := canon tw (move e y)
  rep := Im xs
  lab := lab hp hr tw
  dom y := domB tw y = true
  inj _ _ h h' e := lab_inj hp hr h h' e
  rep_mul h h' := h.mul hm h'
  rep_act {e g} h y _ := by
    constructor
    · have hl : move e y < 256 := by
        have h1 := pull_lt e (y%16); have h2 := pull_lt e (y/16%16); rw [move]; omega
      cases tw
      · simp only [domB,canon,cond_false,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq]; exact ⟨hl,trivial⟩
      · simp only [domB,canon,cond_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq]
        have ht := twn_lt (move e y)
        have htt : twn (twn (move e y)) = move e y :=
          fn_inj hp hr (twn_lt _) hl (by rw [fn_twn,fn_twn,twist_twist])
        have hd : ∀ a b : ℕ, Nat.min a b = a ∨ Nat.min a b = b := fun a b => by
          rcases Nat.le_total a b with h | h
          · exact .inl (Nat.min_eq_left h)
          · exact .inr (Nat.min_eq_right h)
        rcases hd (move e y) (twn (move e y)) with q | q
        · rw [q]; exact ⟨hl,q⟩
        · rw [q,htt]; exact ⟨ht,(Nat.min_comm _ _).trans q⟩
    · rw [lab_canon]
      refine lab_ext fun f => ?_
      change ((fun x => f (g x)) = _ ∨ (_ ∧ (fun x => f (g x)) = _)) ↔ (f = _ ∨ (_ ∧ f = _))
      rw [fn_move hp hr h hx hS]
      have key (u : Fn Q) : (fun x => f (g x)) = u ↔ f = fun x => u (g.symm x) := by
        constructor
        · rintro rfl; funext x; simp
        · rintro rfl; funext x; simp
      rw [key,key]; rfl

end

end Gruppen2048.Fifth.Sym
