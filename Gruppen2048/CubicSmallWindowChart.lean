module

public import Gruppen2048.CubicSmallWindow

/-! Bounded blocks of a single pivot chart. A block can be checked
without constructing the other entries of the chart. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Shift

open Pairing Wide Wide.Three Support Packed

variable {d n e h m t w z k a : ℕ} {ps : Places} {D : Data n t}
    {gs : List ℕ} {S : Shape h t} {xs : List (List ℕ)}

def point (m : ℕ) (S : Shape h t) (xs : List (List ℕ)) (i : ℕ) :=
  linearValue (m*h) (xs.map (mix (S.chart.2.map (atColumn m i))))

def piece (w m k a : ℕ) (S : Shape h t) (xs : List (List ℕ)) :=
  batch w (2^k) (m*h)
    (S.chart.2.map fun cs => column w m k (cs.map (freeze k a))) xs

theorem piece_eq (hr : m*h ≤ w) (hl : xs.length ≤ w)
    (hb : ∀ ys ∈ xs, ∀ y ∈ ys, y < 2^m) (hs : 2^k * 2^xs.length < base w - 1)
    (hv : piece w m k a S xs = z) : Span (window (point m S xs) k) a 1 z := by
  let ms := S.chart.2.map fun cs i => atColumn m (2^k*a+i) cs
  let fs := xs.map fun ys i => mix (ms.map (fun f => f i)) ys
  have he (ys : List ℕ) (hy : ys ∈ xs) :=
    mix_eq ms ys hr (k := 2^k) (by
      intro f hf y hy' i _
      obtain ⟨cs,hcs,rfl⟩ := List.mem_map.mp hf
      have hh := (Shape.charts_good [S] S.chart (by simp) _ hcs).1
      exact (column_lt (hb ys hy y hy') _ cs).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left m hh)))
  have hw : xs.map (mix (ms.map (Packed.pack w (2^k)))) = fs.map (Packed.pack w (2^k)) := by
    conv_rhs => unfold fs; rw [List.map_map]
    exact List.map_congr_left fun ys hy => (he ys hy).1
  have ha : ∀ f ∈ fs, ∀ i < 2^k, f i < 2^(m*h) := by
    intro f hf
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hf
    exact (he ys hy).2
  have hx : fs.length = xs.length := List.length_map _
  have hm : (S.chart.2.map fun cs => column w m k (cs.map (freeze k a))) =
      ms.map (Packed.pack w (2^k)) := by
    simp only [ms,List.map_map,Function.comp_def,column_window]
  rw [piece,batch,hm,hw,batched_eq fs hr (by omega) ha (by rw [hx];exact hs)] at hv
  apply Span.one
  simpa only [fs,ms,window,point,List.map_map,Function.comp_def] using hv

theorem span_eq
    (he : columns (shearTable d e ps D.projection D.basis) = xs)
    (hk : k ≤ S.q) (hu : Span (window (point m S xs) k) 0 (2^(S.q-k)) z) :
    weights D d e m ps [S] = z := by
  have H := whole hk hu
  rw [weights,he,Shape.allRows,List.flatMap_singleton,Shape.chartList,List.map_ofFn,
    List.sum_ofFn]
  rw [← Fin.sum_univ_eq_sum_range] at H
  exact Eq.trans (Finset.sum_congr rfl fun i _ => by
    simp only [point,Shape.chart,List.map_ofFn,Shape.atColumn_eq,Echelon.maskList,Function.comp_def]
    rfl) H

theorem sum_append {L K : List (Shape h t)} {z' : ℕ}
    (hL : weights D d e m ps L = z) (hK : weights D d e m ps K = z') :
    weights D d e m ps (L++K) = z+z' := by rw [append,hL,hK]

#print axioms piece_eq
#print axioms span_eq

end Gruppen2048.Binary.Third.Small.Shift
