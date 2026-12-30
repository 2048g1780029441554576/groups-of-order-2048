module

public import Gruppen2048.FifthSymReal

/-! Die Konsistenzformen gelten für jeden Kozykel. Zusammen mit `Frame.realize` beschreiben sie die Relatorwerte
genau. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext

variable {A : Type} [AddCommGroup A] {O : Op A} {J : ℕ} {t : ℕ → A}

section
variable {G : Type} [Group G] {ι : Multiplicative A →* G} {trs : List TRow} {ys : List G}

/-- Konjugation mit y, ausgedrückt durch die neue Zeile, auf einem Endstück. -/
theorem conj_tw (hJ : J ≤ 40) (h : TRel O J t ι trs ys) (y : G) (g : ℕ)
    (hy : ∀ a, y * ι (.ofAdd a) = ι (.ofAdd (actA O g a)) * y) (ys' : List G) (zs : List Pt)
    (hz : ys'.map (fun z => y * z * y⁻¹) = zs.map (val O J t ι ys)) (p : Pt) :
    val O J t ι ys (tw (smul trs) g zs p) = y * val O J t ι ys' p * y⁻¹ := by
  have hm := smul_val hJ trs ys h
  let c : G →* G := (MulAut.conj y).toMonoidHom
  have h1 := PC.word_map c ys' p.2
  have h2 : ys'.map c = zs.map (val O J t ι ys) := hz
  rw [h2] at h1
  have h3 : ι (.ofAdd (actA O g (ev O J t p.1))) = y * ι (.ofAdd (ev O J t p.1)) * y⁻¹ := by
    rw [hy,mul_inv_cancel_right]
  rw [tw,hm,seval_val ys hm,h1,val,PC.word_zero,mul_one,ev_act O J t hJ,h3,val]
  change _ * (y * _ * y⁻¹) = _
  simp only [mul_assoc,inv_mul_cancel_left]

theorem zero_of_pair (hι : Function.Injective ι) (ys : List G) (p : Pt × Pt) (hs : Same p = true)
    (h : val O J t ι ys p.1 = val O J t ι ys p.2) : ev O J t (diff p) = 0 := by
  have h1 := diff_val (O := O) (J := J) (t := t) (ι := ι) ys p hs
  rw [h,mul_inv_cancel] at h1
  exact congrArg Multiplicative.toAdd (hι (h1.symm.trans (map_one ι).symm))

theorem condR_val (hJ : J ≤ 40) (h : TRel O J t ι trs ys) (y : G) (g : ℕ)
    (hy : ∀ a, y * ι (.ofAdd a) = ι (.ofAdd (actA O g a)) * y) :
    ∀ (ss : List TRow) (ys' : List G) (zs : List Pt), TRel O J t ι ss ys' →
      ys'.map (fun z => y * z * y⁻¹) = zs.map (val O J t ι ys) →
      ∀ p ∈ condR (smul trs) g ss zs, val O J t ι ys p.1 = val O J t ι ys p.2
  | [],_,_,_,_,p,hp => by simp [condR] at hp
  | _::_,_,[],_,_,p,hp => by simp [condR] at hp
  | s::ss,[],_::_,h',_,_,_ => h'.elim
  | s::ss,x::xs,z::zs,h',hz,p,hp => by
    have hm := smul_val hJ trs ys h
    simp only [List.map_cons,List.cons.injEq] at hz
    obtain ⟨h1,h2⟩ := hz
    have ht := conj_tw hJ h y g hy xs zs h2
    simp only [condR,List.mem_cons,List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · change val O J t ι ys (smul trs z z) = val O J t ι ys (tw (smul trs) g zs s.sq)
      rw [hm,ht,← h1,← h'.2.2.1]; group
    · obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
      have hi1 : i < zs.length := by simp at hi; omega
      have hi2 : i < s.images.length := by simp at hi; omega
      have hi3 : i < xs.length := by have := congrArg List.length h2; simp at this; omega
      simp only [List.getElem_zipWith]
      rw [hm,hm,ht]
      have e1 : y * xs[i] * y⁻¹ = val O J t ι ys zs[i] := by
        have := congrArg (fun l => l[i]?) h2
        simpa [hi1,hi3] using this
      have e2 : x * xs[i] * x⁻¹ = val O J t ι xs s.images[i] := by
        have := congrArg (fun l => l[i]?) h'.2.2.2
        simpa [hi2,hi3] using this
      rw [← e1,← e2,← h1]; group
    · exact condR_val hJ h y g hy ss xs zs h'.1 h2 p hp

theorem conds_val (hJ : J ≤ 40) (hι : Function.Injective ι) : ∀ (trs : List TRow) (ys : List G), TRel O J t ι trs ys →
    ∀ p ∈ allConds trs, Same p = true → ev O J t (diff p) = 0
  | [],_,_,p,hp,_ => by simp [allConds] at hp
  | _::_,[],h,_,_,_ => h.elim
  | r::rs,y::ys,h,p,hp,hs => by
    have hm := smul_val hJ rs ys h.1
    have ht := conj_tw hJ h.1 y r.flag h.2.1 ys r.images h.2.2.2
    rw [allConds,List.mem_append,stepConds,List.mem_append,List.mem_cons] at hp
    rcases hp with (hp | rfl | hp) | hp
    · exact zero_of_pair hι ys p hs (condR_val hJ h.1 y r.flag h.2.1 rs ys r.images h.1 h.2.2.2 p hp)
    · refine zero_of_pair hι ys _ hs ?_
      change val O J t ι ys (tw _ _ _ _) = val O J t ι ys r.sq
      rw [ht,← h.2.2.1]; group
    · refine zero_of_pair hι ys _ hs ?_
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
      have hi1 : i < r.images.length := by simpa using hi
      have hi3 : i < ys.length := by have := congrArg List.length h.2.2.2; simp at this; omega
      simp only [List.getElem_mapIdx]
      have e1 : y * ys[i] * y⁻¹ = val O J t ι ys r.images[i] := by
        have := congrArg (fun l => l[i]?) h.2.2.2
        simpa [hi1,hi3] using this
      have e2 : val O J t ι ys (((0,0),0),2^i) = ys[i] := by simp [val,ev_zero,PC.word_single ys i hi3]
      rw [hm,hm,ht,e2,← e1,← h.2.2.1]; group
    · exact conds_val hJ hι rs ys h.1 p hp hs

end

variable {Q : Type} [Group Q] {φ : Q →* AddAut A} {rs : Code} {xs : List Q} {gs : List ℕ}

theorem Frame.conds (F : Frame O φ rs xs gs J) (f : cocycles φ) {p : Pt × Pt}
    (hp : p ∈ allConds (withTails one rs gs 0)) (hs : Same p = true) : ev O J (tl rs xs f) (diff p) = 0 :=
  conds_val F.small (incHom_injective f) _ _ (F.trel f) p hp hs

end Gruppen2048.Fifth.Sym
