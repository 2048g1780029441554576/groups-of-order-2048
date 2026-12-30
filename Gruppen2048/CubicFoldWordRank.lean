module

public import Gruppen2048.CubicFoldGenerators
public import Gruppen2048.CubicFoldCat
public import Gruppen2048.CubicEvalWeight

/-! Der Rang der gemeinsamen Abbildung wird aus gepackten Wörtern berechnet.
Die Wörter der Rohabbildung und des Normalteils werden durch Null auf die
Nebenbedingungen fortgesetzt, die Wörter des mittleren Anteils tragen die
Nebenbedingungen bereits mit sich. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

/-- Das Wort Null stellt den Nullvektor dar. -/
theorem joinedWords_unpack_zero (n : ℕ) : unpack n 0 = 0 := by
  funext i
  change (if (0 : ℕ).testBit i.val then (1 : F) else 0) = 0
  exact ite_eq_right (by simp)

/-- Fortsetzung durch Null: Stellen die Wörter `xs` das Bild von `S` unter
`g` dar, so stellen die durch Null verlängerten Wörter das Bild der
eingebetteten Menge unter der gemeinsamen Kodierung dar. -/
theorem joinedWords_extend {p n : ℕ} {W E : Type} [AddCommGroup W] [Module F W]
    [AddCommGroup E] [Module F E] (g : W →ₗ[F] Vec p) (e : E →ₗ[F] Vec n)
    {xs : List ℕ} {S : Set W} (h : values p xs = g '' S) :
    values (p+n) (xs.map (fun z => catBits p z 0)) =
      (catMap g e) '' ((fun w : W => (w,(0 : E))) '' S) := by
  have h0 : unpack n 0 = e 0 := by
    rw [map_zero]
    exact joinedWords_unpack_zero n
  have key : ∀ (z : ℕ) (w : W), unpack p z = g w →
      unpack (p+n) (catBits p z 0) = catMap g e (w,(0 : E)) :=
    fun z w hz => unpack_cat g e hz h0
  ext v
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    have hm : unpack p z ∈ values p xs := ⟨z,hz,rfl⟩
    rw [h] at hm
    obtain ⟨w,hw,hg⟩ := hm
    exact ⟨(w,(0 : E)),⟨w,hw,rfl⟩,(key z w hg.symm).symm⟩
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    have hm : g w ∈ values p xs := by
      rw [h]
      exact ⟨w,hw,rfl⟩
    obtain ⟨z,hz,hg⟩ := hm
    exact ⟨catBits p z 0,List.mem_map.mpr ⟨z,hz,rfl⟩,key z w hg⟩

/-- Die unverschobenen Wörter `ws` stellen genau die Abflachungen der
reinen Auswertungen mit Werten in `vectors D ws` dar. -/
theorem joinedWords_pin {k m : ℕ} {ws : List ℕ} {V : Type} [AddCommGroup V] [Module F V]
    (D : V ≃ₗ[F] Vec m) (hw : ∀ w ∈ ws, w < 2^m) :
    values ((k+1)*m) ws = (flatten D k) '' (pin k '' vectors D ws) := by
  ext v
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hc : D (D.symm (unpack m y)) = unpack m y := D.apply_symm_apply _
    exact ⟨pin k (D.symm (unpack m y)),⟨D.symm (unpack m y),⟨y,hy,hc⟩,rfl⟩,
      slackWord_pin D (hw y hy) hc⟩
  · rintro ⟨_,⟨u,⟨y,hy,hc⟩,rfl⟩,rfl⟩
    exact ⟨y,hy,(slackWord_pin D (hw y hy) hc).symm⟩

/-- Allgemeine Rangformel: Die Rohwörter `rs` dürfen ein beliebiges
Erzeugendensystem `S` des Bildes der Rohabbildung darstellen. -/
theorem joinedRank_of_values {k m n : ℕ} {rs ws ts : List ℕ} {V E R U : Type}
    [AddCommGroup V] [Module F V] [AddCommGroup E] [Module F E]
    [AddCommGroup R] [Module F R] [AddCommGroup U] [Module F U]
    (D : V ≃ₗ[F] Vec m) (e : E →ₗ[F] Vec n) (he : Function.Injective e)
    (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (y : Vec k)
    (q : R →ₗ[F] U →ₗ[F] V) (a : Vec k →ₗ[F] U) (C : R →ₗ[F] E)
    (S : Set (Blocks k V)) (T : Set (Output k V × E))
    (hs : LinearMap.range (raw f A (0 : Vec 0 →ₗ[F] Vec k) y) = Submodule.span F S)
    (hr : values ((k+1)*m) rs = (flatten D k) '' S)
    (hw : ∀ w ∈ ws, w < 2^m) (hN : N = Submodule.span F (vectors D ws))
    (ht : LinearMap.range (middleMap q a C) = Submodule.span F T)
    (hts : values ((k+1)*m+n) ts = (catMap (flatten D k) e) '' T) :
    boundedRank ((k+1)*m+n)
        (((rs ++ ws).map (fun z => catBits ((k+1)*m) z 0)) ++ ts) =
      Module.finrank F (LinearMap.range (joined f N A y q a C)) := by
  -- Rohwörter und Normalteilwörter stellen zusammen die Vereinigung dar.
  have h1 : values ((k+1)*m) (rs ++ ws) =
      (flatten D k) '' (S ∪ pin k '' vectors D ws) := by
    rw [values_append,hr,joinedWords_pin D hw,Set.image_union]
  have h2 := joinedWords_extend (flatten D k) e h1
  -- Die eingebettete Vereinigung zerfällt in die beiden Erzeugermengen.
  have h3 : (fun w : Blocks k V => (w,(0 : E))) '' (pin k '' vectors D ws) =
      (fun v : V => (((0,0,v) : Blocks k V),(0 : E))) '' vectors D ws :=
    Set.image_image _ _ _
  have h4 : (fun w : Blocks k V => (w,(0 : E))) '' (S ∪ pin k '' vectors D ws) =
      ((fun w : Blocks k V => (w,(0 : E))) '' S) ∪
        ((fun v : V => (((0,0,v) : Blocks k V),(0 : E))) '' vectors D ws) := by
    rw [Set.image_union,h3]
  -- Alle Wörter zusammen stellen das Bild des Erzeugendensystems dar.
  have h5 : values ((k+1)*m+n)
        (((rs ++ ws).map (fun z => catBits ((k+1)*m) z 0)) ++ ts) =
      (catMap (flatten D k) e) ''
        ((((fun w : Blocks k V => (w,(0 : E))) '' S) ∪
          ((fun v : V => (((0,0,v) : Blocks k V),(0 : E))) '' vectors D ws)) ∪ T) := by
    rw [values_append,h2,hts,h4]
    exact (Set.image_union _ _ _).symm
  -- Das Bild der gemeinsamen Abbildung wird in der Kodierung aufgespannt.
  have h6 := joined_span f N A y q a C S T (vectors D ws) hs ht hN
  have h7 : Submodule.map (catMap (flatten D k) e)
        (LinearMap.range (joined f N A y q a C)) =
      Submodule.span F ((catMap (flatten D k) e) ''
        ((((fun w : Blocks k V => (w,(0 : E))) '' S) ∪
          ((fun v : V => (((0,0,v) : Blocks k V),(0 : E))) '' vectors D ws)) ∪ T)) := by
    rw [h6]
    exact Submodule.map_span (catMap (flatten D k) e) _
  refine boundedRank_cat (flatten D k) e (flatten_injective D k) he
    (LinearMap.range (joined f N A y q a C)) _ ?_
  rw [h5]
  exact h7.symm

/-- Der beschränkte Rang der gepackten Wörter ist die Dimension des Bildes
der gemeinsamen Abbildung. -/
theorem joined_words {k m n : ℕ} {fs ws as ts : List ℕ} {V E R U : Type}
    [AddCommGroup V] [Module F V] [AddCommGroup E] [Module F E]
    [AddCommGroup R] [Module F R] [AddCommGroup U] [Module F U]
    (D : V ≃ₗ[F] Vec m) (e : E →ₗ[F] Vec n) (he : Function.Injective e)
    (f : V →ₗ[F] V) (N : Submodule F V) (A : First k) (x : ℕ)
    (q : R →ₗ[F] U →ₗ[F] V) (a : Vec k →ₗ[F] U) (C : R →ₗ[F] E)
    (hf : Represents D f fs) (ha : Encodes A as) (hw : ∀ w ∈ ws, w < 2^m)
    (hN : N = Submodule.span F (vectors D ws)) (T : Set (Output k V × E))
    (ht : LinearMap.range (middleMap q a C) = Submodule.span F T)
    (hts : values ((k+1)*m+n) ts = (catMap (flatten D k) e) '' T) :
    boundedRank ((k+1)*m+n)
        (((rawWords m k fs as x ++ ws).map (fun z => catBits ((k+1)*m) z 0)) ++ ts) =
      Module.finrank F (LinearMap.range (joined f N A (unpack k x) q a C)) :=
  joinedRank_of_values D e he f N A (unpack k x) q a C _ T
    (raw_span D f A (unpack k x)) (raw_words D f A hf ha x) hw hN ht hts

end Gruppen2048.Binary.Third.Pairing.Fold
