module

public import Gruppen2048.ChainShape
public import Gruppen2048.Census

/-! # Die Typen in Fall I

`fall_card`: Die Anzahl der Isomorphietypen der Ordnung 2^(d+k+h+3) in Fall I
mit Schichten d, k+1, 1^(h+2) ist die Anzahl der Klassen `FallTypes (tw h) d k`.
Für h ≥ 1 ist `tw h = 0`, dann enthält dieser Typ h nicht. `ChainBridge` zeigt,
dass auch h = 0 dieselbe Anzahl liefert.
-/

@[expose] public section

namespace Gruppen2048.Chain

open Gruppen2048.Binary (Vec)

variable {d k h : ℕ}

theorem Shape.card {G : Type} [Group G] (S : Shape G d k h) : Nat.card G = 2^(d+k+h+3) := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (series G 1),S.first,S.second,← pow_add]
  congr 1; omega

/-- Abgeschlossene, echte Daten. -/
abbrev Good (d k : ℕ) := {D : Datum (Vec d) (Vec k) // D.Closed ∧ D.Proper}

/-- Isomorphismen echter Modelle erhalten {v = 0} von selbst. -/
theorem keeps {D D' : Datum (Vec d) (Vec k)} (hD : D.Closed) (hP : D.Proper) (hD' : D'.Closed)
    (hP' : D'.Proper) (F : Model D h ≃* Model D' h) (x : Model D h) : (F x).v = 0 ↔ x.v = 0 := by
  let : Group (Model D' h) := Model.group hD' h
  rw [← first_of hD' hP' (MulEquiv.refl _) (F x)]
  exact first_of hD hP F x

/-- Die Isomorphie echter Modelle ist die Existenz eines Links. -/
theorem good_iso (D D' : Good d k) (h : ℕ) :
    Nonempty (Model D.1 h ≃* Model D'.1 h) ↔ Nonempty (Link (tw h) D.1 D'.1) := by
  rw [← iso_iff_link D.2.1 D'.2.1 vec_twice vec_twice h]
  exact ⟨fun ⟨F⟩ => ⟨F,keeps D.2.1 D.2.2 D'.2.1 D'.2.2 F⟩,fun ⟨F,_⟩ => ⟨F⟩⟩

theorem tw_surjective (e : F2) : ∃ h, tw h = e := by
  rcases dich e with h | h
  · exact ⟨1,by rw [h]; rfl⟩
  · exact ⟨0,by rw [h]; rfl⟩

def linkRel (e : F2) (d k : ℕ) : Setoid (Good d k) where
  r D D' := Nonempty (Link e D.1 D'.1)
  iseqv := by
    obtain ⟨h,rfl⟩ := tw_surjective e
    exact {
      refl := fun D => (good_iso D D h).mp ⟨MulEquiv.refl _⟩
      symm := fun {D D'} e => by
        obtain ⟨F⟩ := (good_iso D D' h).mpr e
        exact (good_iso D' D h).mp ⟨F.symm⟩
      trans := fun {D D' D''} e f => by
        obtain ⟨F⟩ := (good_iso D D' h).mpr e
        obtain ⟨F'⟩ := (good_iso D' D'' h).mpr f
        exact (good_iso D D'' h).mp ⟨F.trans F'⟩ }

/-- Die Klassen der Daten in Fall I. Der Schalter e ist 1 bei genau zwei Einsen und
0 bei mindestens drei Einsen. -/
abbrev FallTypes (e : F2) (d k : ℕ) := Quotient (linkRel e d k)

/-- Ein Typ der Ordnung n liegt in Fall I mit Schichten d, k+1, 1^(h+2). -/
def IsFall {n : ℕ} (d k h : ℕ) (t : Types n) : Prop :=
  ∃ a : Law n, isoType a = t ∧ Tail (Carrier a) ∧ Shape (Carrier a) d k h

theorem fall_card (d k h : ℕ) :
    Nat.card {t : Types (2^(d+k+h+3)) // IsFall d k h t} = Nat.card (FallTypes (tw h) d k) := by
  have laws (D : Good d k) : ∃ a : Law (2^(d+k+h+3)), Nonempty (Model D.1 h ≃* Carrier a) := by
    let : Group (Model D.1 h) := Model.group D.2.1 h
    have := Link.finite_model (D := D.1) h
    obtain ⟨a,⟨e⟩⟩ := represented (Model D.1 h) (shape_of D.2.1 D.2.2 (MulEquiv.refl _)).2.card
    exact ⟨a,⟨e.symm⟩⟩
  choose law iso using laws
  have same (D D' : Good d k) : isoType (law D) = isoType (law D') ↔ Nonempty (Link (tw h) D.1 D'.1) := by
    rw [isoType_eq_iff,← good_iso D D' h]
    exact ⟨fun ⟨e⟩ => ⟨((iso D).some.trans e).trans (iso D').some.symm⟩,
      fun ⟨e⟩ => ⟨((iso D).some.symm.trans e).trans (iso D').some⟩⟩
  let f : FallTypes (tw h) d k → {t : Types (2^(d+k+h+3)) // IsFall d k h t} :=
    Quotient.lift (fun D => ⟨isoType (law D),law D,rfl,shape_of D.2.1 D.2.2 (iso D).some⟩)
      (fun D D' e => Subtype.ext ((same D D').mpr e))
  have hf : Function.Bijective f := by
    constructor
    · intro u v
      refine Quotient.inductionOn₂ u v ?_
      intro D D' e
      exact Quotient.sound ((same D D').mp (congrArg Subtype.val e))
    · rintro ⟨t,a,rfl,T,S⟩
      obtain ⟨D,hD,F,hF⟩ := S.model T
      let D' : Good d k := ⟨D,hD,proper_of hD F hF⟩
      exact ⟨Quotient.mk _ D',Subtype.ext ((isoType_eq_iff _ _).mpr
        ⟨(iso D').some.symm.trans F⟩)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

/-- Fall I für Typen der Ordnung 2048: Quadrieren von P₂ nach P₃/P₄ ist nicht null. -/
def Squares (t : T) : Prop :=
  ∃ a : Law 2048, isoType a = t ∧ ∃ u ∈ series (Carrier a) 2, u^2 ∉ series (Carrier a) 4

def tailProfile (d k h : ℕ) : List ℕ := d :: (k+1) :: List.replicate (h+2) 1

theorem profile_isFall (hs : d+k+h+3 = 11) (t : T) :
    IsFall d k h t ↔ profile t = tailProfile d k h ∧ Squares t := by
  constructor
  · rintro ⟨a,rfl,Ta,S⟩
    obtain ⟨D,hD,F,hF⟩ := S.model Ta
    have hP := proper_of hD F hF
    have hc : ∀ i, i ≤ h+2 → Nat.card (series (Carrier a) (i+2)) = 2^(h+2-i) := by
      intro i hi
      rw [deeper_of hD hP F i,Nat.card_zpowers,orderOf_pow_of_dvd (by positivity)
        (by rw [order_root hD F]; exact pow_dvd_pow 2 (by omega)),order_root hD F,
        Nat.pow_div (by omega) (by decide)]
      congr 1; omega
    have hw : ∀ i, i ≤ h+2 → weight (isoType a) (i+2) = h+2-i := by
      intro i hi
      rw [weight_mk,hc i hi,Nat.log_pow (by decide)]
    have hw1 : weight (isoType a) 1 = h+2+(k+1) := by
      rw [weight_mk,S.second,Nat.log_pow (by decide)]
    have hh : height (isoType a) = h+4 := by
      apply le_antisymm
      · rw [height_le_iff]; have := hw (h+2) le_rfl; rw [this,Nat.sub_self]
      · by_contra hn
        have h1 := (height_le_iff (isoType a) (h+3)).mp (by omega)
        have h2 := hw (h+1) (by omega)
        rw [show h+1+2 = h+3 by omega,h1] at h2
        omega
    refine ⟨?_,a,rfl,Ta.square⟩
    rw [profile,hh]
    apply List.ext_getElem
    · simp [tailProfile]
    · intro i h1 h2
      simp only [List.length_map,List.length_range] at h1
      rw [List.getElem_map,List.getElem_range,layer]
      match i with
      | 0 => rw [weight_start,hw1]; simp [tailProfile]; omega
      | 1 =>
        have := hw 0 (by omega)
        rw [hw1,this]; simp [tailProfile]
      | i+2 =>
        rw [hw i (by omega),show i+2+1 = (i+1)+2 by ring,hw (i+1) (by omega)]
        simp [tailProfile]; omega
  · rintro ⟨hp,a,rfl,u,hu,hu'⟩
    have hl : height (isoType a) = h+4 := by
      rw [← profile_length,hp]; simp [tailProfile]
    have hy : ∀ i (hi : i < h+4), layer (isoType a) i =
        (tailProfile d k h)[i]'(by simp [tailProfile]; omega) := by
      intro i hi
      have : (profile (isoType a))[i]'(by rw [profile_length,hl]; exact hi) = layer (isoType a) i := by
        simp [profile]
      rw [← this]; congr 1
    have l0 : layer (isoType a) 0 = d := hy 0 (by omega)
    have l1 : layer (isoType a) 1 = k+1 := hy 1 (by omega)
    have l2 : layer (isoType a) 2 = 1 := by rw [hy 2 (by omega)]; simp [tailProfile]
    have l3 : layer (isoType a) 3 = 1 := by rw [hy 3 (by omega)]; simp [tailProfile]
    refine ⟨a,rfl,tail_of_layers a l2 l3 ⟨u,hu,hu'⟩,?_⟩
    have a01 := weight_antitone (isoType a) (Nat.zero_le 1)
    have a12 := weight_antitone (isoType a) (show 1 ≤ 2 by decide)
    have ws := weight_start (isoType a)
    change weight (isoType a) 0 - weight (isoType a) 1 = d at l0
    change weight (isoType a) 1 - weight (isoType a) 2 = k+1 at l1
    have w1 : weight (isoType a) 1 = h+2+(k+1) := by omega
    have w2 : weight (isoType a) 2 = h+2 := by omega
    refine ⟨?_,by rw [order_series,w1],by rw [order_series,w2]⟩
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (series (Carrier a) 1)
    rw [order_law,order_series,w1,show 11 = d+(h+2+(k+1)) by omega,pow_add] at h1
    exact (Nat.eq_of_mul_eq_mul_right (by positivity) h1).symm

end Gruppen2048.Chain
