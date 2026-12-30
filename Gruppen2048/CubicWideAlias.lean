module

public import Gruppen2048.CubicWideCoordinates

/-! Certify compression of the lower block by exhibiting a conjugator
for every sampled word. No centralizer order or orbit size is assumed. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Pairing Three

variable {d e r n : ℕ} {s : Family d e} {I : Type} {E : Split d r n}
  {a : I → First r}

structure Alias where
  src : ℕ
  dst : ℕ × ℕ
  fs : List ℕ
  t : ℕ

namespace Alias

def col (n b i : ℕ) := (b >>> (n*i)) % 2^n

abbrev Good (r n : ℕ) (as cs : List ℕ) (x : Alias) : Prop :=
  GoodMatrix n x.fs ∧
  (∀ i : Fin n, applyBits x.fs cs[i.val]! = applyBits cs x.fs[i.val]!) ∧
  ∀ i : Fin r, col n x.src i.val =
    applyBits x.fs (col n x.dst.1 i.val) ^^^ col n (applyBits (shiftWords r n as cs) x.t) i.val

theorem central {c : First n} {fs cs : List ℕ}
    (hc : Encodes c cs) (hf : GoodMatrix n fs)
    (h : ∀ i : Fin n, applyBits fs cs[i.val]! = applyBits cs fs[i.val]!) :
    decode n fs * c * (decode n fs)⁻¹ = c := by
  rw [mul_inv_eq_iff_eq_mul]
  have he := decode_encodes hf
  suffices (decode n fs * c).toLinearMap = (c * decode n fs).toLinearMap from
    LinearEquiv.ext (fun v => LinearMap.congr_fun this v)
  apply lift_hom_ext
  intro i
  rw [← Interval.unit_single_id]
  change decode n fs (c (unit i)) = c (decode n fs (unit i))
  rw [hc.2.2,he.2.2,← he.apply,← hc.apply,h]

theorem lowerAdd {f : First n} {fs : List ℕ} (hf : Encodes f fs)
    (x y z : ℕ) (h : ∀ i : Fin r, col n x i.val =
      applyBits fs (col n y i.val) ^^^ col n z i.val) :
    lowerOf r n x = f.toLinearMap.comp (lowerOf r n y) + lowerOf r n z := by
  apply lift_hom_ext
  intro i
  rw [← Interval.unit_single_id,LinearMap.add_apply,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap,lowerOf_apply,lowerOf_apply,lowerOf_apply,← hf.apply,← unpack_xor]
  exact congrArg (unpack n) (h i)

theorem shift_mem {c : First n} {a : First r} {as cs : List ℕ}
    (ha : Encodes a as) (hc : Encodes c cs) (t : ℕ) :
    lowerOf r n (applyBits (shiftWords r n as cs) t) ∈ LinearMap.range (shifts a c) := by
  apply shiftWords_le ha hc
  rw [← wordMap_span,lowerOf,← wordMap_apply]
  exact LinearMap.mem_range_self _ _

variable (D : BlockData s E a) (h : ℕ) (i : I) (c : First n)

noncomputable def eval (b : ℕ) : ℕ := parentScore h (D.element i c (lowerOf r n b))

theorem eq {as cs : List ℕ} (ha : Encodes (a i) as) (hc : Encodes c cs)
    (x : Alias) (hx : x.Good r n as cs) : eval D h i c x.src = eval D h i c x.dst.1 := by
  have he := central hc hx.1 hx.2.1
  obtain ⟨t,ht⟩ := shift_mem ha hc x.t
  have hb := lowerAdd (decode_encodes hx.1) _ _ _ hx.2.2
  rw [← ht] at hb
  have hg := D.conj i c (lowerOf r n x.dst.1) (decode n x.fs) t
  rw [he] at hg
  rw [eval,eval,hb]
  exact (parentScore_conj h _ _ hg).symm

def total (xs : List Alias) := (xs.map fun x => x.dst.2).sum

abbrev Cover (r n : ℕ) (as cs ws : List ℕ) (ys : List (ℕ × ℕ)) (xs : List Alias) : Prop :=
  xs.map src = (List.range (2^ws.length)).map (applyBits ws) ∧
  ∀ x ∈ xs, x.Good r n as cs ∧ x.dst ∈ ys

theorem sum {as cs ws : List ℕ} (ha : Encodes (a i) as) (hc : Encodes c cs)
    (hr : boundedRank (r*n) (ws ++ shiftWords r n as cs) = r*n)
    (ys : List (ℕ × ℕ)) (xs : List Alias) (hx : Cover r n as cs ws ys xs)
    (hy : ∀ y ∈ ys, eval D h i c y.1 = y.2) :
    D.lowerSum h i c = 2^(r*n) * total xs / 2^ws.length := by
  have he : xs.map (fun x => x.dst.2) =
      (List.range (2^ws.length)).map (fun z => eval D h i c (applyBits ws z)) := by
    change _ = (List.range (2^ws.length)).map ((eval D h i c) ∘ (applyBits ws))
    rw [← List.map_map,← hx.1,List.map_map]
    refine List.map_congr_left fun x hmem => ?_
    have ht := hx.2 x hmem
    exact ((eq D h i c ha hc x ht.1).trans (hy _ ht.2)).symm
  rw [D.lowerSum_words h i _ ha hc ws hr,total,he]
  rfl

#print axioms sum

end Alias

end Gruppen2048.Binary.Third.Wide
