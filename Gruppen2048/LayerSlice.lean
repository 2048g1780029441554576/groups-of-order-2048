module

public import Gruppen2048.LayerPack

/-! Die freie vierte Schicht ist nach Festlegung der f-Koeffizienten
ein einziges k-Tupel quadratischer Formen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {d e k : ℕ} {s : Family d e} {ω : Cubic d k}
    {S : Vec e →ₗ[F] Vec k} {B : ActionData d e k}

theorem split_bil {c : Cochain d k} (h0 : ∀ x, c 0 x = 0) (h1 : ∀ x, c x 0 = 0)
    (ha : ∀ x y z, c x y + c (x+y) z = c y z + c x (y+z)) :
    ∃ (p : Pair d → Vec k) (b : Vec d → Vec k), b 0 = 0 ∧
      ∀ x y, c x y - bil p x y + b (x+y) = b x + b y := by
  obtain ⟨p,hp,_⟩ := pair_columns c ha h0
  refine ⟨p,split_diagonal (fun x y => c x y - bil p x y)
    (by simp [h0,bil]) (by simp [h1,bil]) ?_ (fun x => sub_eq_zero.mpr (hp x).symm)⟩
  intro x y z
  rw [sub_add_sub_comm,ha]
  simp only [bil,Pi.add_apply,add_mul,mul_add,add_smul,Finset.sum_add_distrib]
  abel

abbrev Mid (s : Family d e) (ω : Cubic d k) (S : Vec e →ₗ[F] Vec k) (B : ActionData d e k)
    (t : V d → V d → Third.Carrier S) :=
  (middle s).Output Multiplicative.toAdd S B (multi ω) t

def unpackMid (s : Family d e) (S : Vec e →ₗ[F] Vec k) (B : ActionData d e k)
    (t : V d → V d → Third.Carrier S) :=
  (middle s).pack Multiplicative.toAdd S B t

def topAdd (c : Twist s → Twist s → Vec k) (p : Pair d → Vec k) (x y : Twist s) :=
  c x y + bil p x.2 y.2

theorem mid_compare {t t' : V d → V d → Third.Carrier S}
    (ht : Mid s ω S B t) (ht' : Mid s ω S B t') :
    ∃ p : Pair d → Vec k, Exact (fun x y =>
      unpackMid s S B t' x y - topAdd (unpackMid s S B t) p x y) := by
  let L := standardLayers S
  let a (x y : Vec d) := t' (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
  let b (x y : Vec d) := t (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
  obtain ⟨c,hc,h0,h1,ha⟩ := L.difference a b
    (fun x y => (ht'.proj _ _).trans (ht.proj _ _).symm)
    (fun x => (ht'.left _).trans (ht.left _).symm)
    (fun x => (ht'.right _).trans (ht.right _).symm)
    (fun x y z => (ht'.law (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
      (Multiplicative.ofAdd z)).trans (ht.law _ _ _).symm)
  obtain ⟨p,l,_,hl⟩ := split_bil h0 h1 ha
  have he : t' = fun x y => t x y + carrierInc S (c x.toAdd y.toAdd) := by
    funext x y
    change a x.toAdd y.toAdd = b x.toAdd y.toAdd + L.inc (c x.toAdd y.toAdd)
    rw [hc,add_sub_cancel]
  refine ⟨p,fun x => l x.2,fun x y => ?_⟩
  unfold adjust unpackMid topAdd
  dsimp only
  rw [he,Chart.pack_add (middle s) _ S B t (fun a z => c a.toAdd z.toAdd)]
  change _ + c x.2 y.2 - (_ + bil p x.2 y.2) + l (x.2+y.2) - l x.2 - l y.2 = 0
  rw [add_sub_add_left_eq_sub,hl]
  abel

theorem inflated_add {c : Twist s → Twist s → Vec k} (hc : Inflated s ω c)
    (p : Pair d → Vec k) : Inflated s ω (topAdd c p) := by
  refine ⟨⟨fun x => ?_,fun x => ?_⟩,fun x y z => ?_⟩
  · change c 1 x + bil p 0 x.2 = 0
    simp [hc.left,bil]
  · change c x 1 + bil p x.2 0 = 0
    simp [hc.right,bil]
  · rw [← hc.law]
    simp only [diff,topAdd,show ∀ x y : Twist s, (x*y).2 = x.2+y.2 from fun _ _ => rfl,
      bil,Pi.add_apply,add_mul,mul_add,add_smul,Finset.sum_add_distrib]
    abel

noncomputable def origin (s : Family d e) (ω : Cubic d k) (S : Vec e →ₗ[F] Vec k)
    (B : ActionData d e k) (hω : IsTri ω) (hb : Boundary (ω + defect s S B)) :=
  ((output_iff s S B hω).mpr hb).choose

theorem origin_mid (hω : IsTri ω) (hb : Boundary (ω + defect s S B)) :
    Mid s ω S B (origin s ω S B hω hb) := ((output_iff s S B hω).mpr hb).choose_spec

theorem slice_all {c : Twist s → Twist s → Vec k} (hc : Inflated s ω c) (hω : IsTri ω) :
    ∃ (S : Vec e →ₗ[F] Vec k) (B : ActionData d e k) (hb : Boundary (ω + defect s S B))
      (p : Pair d → Vec k), Exact (fun x y =>
        c x y - topAdd (unpackMid s S B (origin s ω S B hω hb)) p x y) := by
  obtain ⟨S,B,hi⟩ := hc.input hω
  obtain ⟨t,ht,he⟩ := hi.packed (multi_reduced hω) (fun _ _ => rfl) rfl
  have hb := (output_iff s S B hω).mp ⟨t,ht⟩
  obtain ⟨p,hp⟩ := mid_compare (origin_mid hω hb) ht
  exact ⟨S,B,hb,p,exact_chain he hp⟩

end Gruppen2048.Binary.Fourth.Layer
