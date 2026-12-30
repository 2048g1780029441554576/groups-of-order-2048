module

public import Gruppen2048.LayerBigBitmap
public import Gruppen2048.ChainKernBasis

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

namespace Form

open Gruppen2048.Chain.Two (applyBits_map applyBits_xor' applyBits_zero')

def project (c : List ℕ) (u : Wire) : Wire :=
  ⟨u.sq.map (applyBits c),u.act.map (List.map (applyBits c))⟩

theorem sample_project (c : List ℕ) (u : Wire) (p q : List ℕ) (j : Ray) :
    (project c u).sampleAt p q j = applyBits c (u.sampleAt p q j) := by
  have act := applyBits_map (applyBits c) (applyBits_zero' c) (applyBits_xor' c)
  simp only [project,Wire.sampleAt,bil2]
  split
  · rw [act]
    simp only [List.map_map,Function.comp_def,act]
  · exact (act _ _).symm

theorem row_project (c xs : List ℕ) (i : ℕ) :
    row (xs.map (applyBits c)) i = applyBits (transpose c.length xs) (row c i) := by
  apply unpack_inj (k := xs.length) _ (applyBits_lt ?_ _)
  · funext j
    have hl : (transpose c.length xs).length = c.length := by simp [transpose]
    rw [row_bit (List.length_map _),map_bang _ j.isLt]
    change unpack (i+1) (applyBits c xs[j.val]!) ⟨i,by omega⟩ = _
    rw [unpack_applyBits (n := c.length) rfl,Finset.sum_apply,unpack_applyBits hl,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    have hk : k.val < (List.range c.length).length := by simp
    rw [Pi.smul_apply,Pi.smul_apply,transpose,map_bang _ hk,
      show (List.range c.length)[k.val]! = k.val by simp,row_bit rfl,row_bit rfl]
    exact mul_comm _ _
  · simpa only [row,List.length_map] using
      pack_bound (fun x : ℕ => x.testBit i) (xs.map (applyBits c))
  · intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact pack_bound _ _

def mark2 (x y : ℕ) := 1 + 2^x + 2^y + 2^(x ^^^ y)

theorem mark2_eq (x y : ℕ) :
    ((List.range (2^2)).map (fun z => 2^applyBits [x,y] z)).sum = mark2 x y := by
  change [2^applyBits [x,y] 0,2^applyBits [x,y] 1,2^applyBits [x,y] 2,2^applyBits [x,y] 3].sum = _
  simp [mark2,applyBits,Nat.add_assoc]

def samples (n : ℕ) (u : Wire) (l : Rays) (m : PQ) :=
  transpose n (l.map (u.sampleAt m.1 m.2))

def image (a b : ℕ) (ys : List ℕ) :=
  mark2 (applyBits ys a) (applyBits ys b)

theorem tag_project (c : List ℕ) (u : Wire) (l : Rays) (m : PQ) :
    (project c u).tag 2 m.1 m.2 l =
      image (row c 0) (row c 1) (samples c.length u l m) := by
  have he : l.map ((project c u).sampleAt m.1 m.2) =
      (l.map (u.sampleAt m.1 m.2)).map (applyBits c) := by
    simp [Function.comp_def,sample_project]
  rw [Wire.tag,he]
  change ((List.range (2^2)).map (fun z => 2^applyBits
    [row ((l.map (u.sampleAt m.1 m.2)).map (applyBits c)) 0,
     row ((l.map (u.sampleAt m.1 m.2)).map (applyBits c)) 1] z)).sum = _
  rw [row_project,row_project,mark2_eq]
  rfl

theorem labels_project {c : List ℕ} {u w : Wire} {l : Rays} {M : List PQ}
    {ys : List (List ℕ)} {a b : ℕ} (hs : M.map (samples c.length u l) = ys)
    (hw : (project c u).sq = w.sq ∧ (project c u).act = w.act ∧ row c 0 = a ∧ row c 1 = b) :
    labels 2 w l M = ys.map (image a b) := by
  obtain ⟨he,hf,rfl,rfl⟩ := hw
  have h : project c u = w := by cases w; exact congrArg₂ Wire.mk he hf
  rw [← h,← hs,labels,List.map_map]
  exact List.map_congr_left fun m _ => tag_project c u l m

#print axioms tag_project
#print axioms labels_project

end Form


end Gruppen2048.Binary.Fourth.Layer.Big
