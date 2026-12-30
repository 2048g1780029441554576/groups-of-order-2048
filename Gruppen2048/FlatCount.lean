module

public import Gruppen2048.FlatCatalog
public import Gruppen2048.ChainBridge
public import Gruppen2048.PcShapeProfile

/-! Aufteilung des Profilzählers in die beiden unabhängig definierten
Parameterräume. Die letzten h+2 Schichten sind eindimensional. -/

@[expose] public section

namespace Gruppen2048.Flat

open PC

variable {d e h : ℕ}

theorem shape_start {G : Type} [Group G] (hg : Shape G d e (h+1)) :
    Line G 2 ∧ Line G 3 ∧ Line G 4 :=
  ⟨layer_line hg.size le_rfl (by omega),layer_line hg.size (by decide) (by omega),
    layer_line hg.size (by decide) (by omega)⟩

theorem no_square (a : Law 2048) : ¬ Chain.Squares (isoType a) ↔ Skip (Carrier a) 2 := by
  constructor
  · intro hn x hx
    by_contra h
    exact hn ⟨a,rfl,x,hx,h⟩
  · rintro hs ⟨b,hb,x,hx,hn⟩
    obtain ⟨i⟩ := (isoType_eq_iff _ _).mp hb
    exact hn (hs.map i.symm.toMonoidHom i.symm.surjective x hx)

theorem shape_type (hd : 0 < d) (he : 0 < e) (a : Law 2048) :
    Shape (Carrier a) d e h ↔ profile (isoType a) = layers d e h ∧ ¬Chain.Squares (isoType a) := by
  have hp : ∀ i ∈ layers d e h, 0 < i := by
    intro i hi
    simp only [layers,List.mem_cons,List.mem_replicate] at hi
    rcases hi with rfl|rfl|⟨_,rfl⟩ <;> omega
  rw [← shape_iff_profile a _ hp,no_square]
  exact ⟨fun h => ⟨h.size,h.skip⟩,fun h => ⟨h.1,h.2⟩⟩

theorem flat_card (hd : 0 < d) (he : 0 < e) (hs : d+e+h+2 = 11) :
    Nat.card {t : T // profile t = layers d e h ∧ ¬ Chain.Squares t} =
      Nat.card (Labels d e h) := by
  let c := catalog d e h
  have rep (i : c.I) : ∃ a : Law 2048, Nonempty ((c.entry i).H ≃* Carrier a) := by
    have hc : Nat.card (c.entry i).H = 2048 := by
      rw [shape_card (c.entry i).shape.size,show (layers d e h).sum = 11 by
        simp [layers,List.sum_replicate]; omega]
      rfl
    obtain ⟨a,⟨j⟩⟩ := represented _ hc
    exact ⟨a,⟨j.symm⟩⟩
  choose law iso using rep
  let f : c.I → {t : T // profile t = layers d e h ∧ ¬ Chain.Squares t} :=
    fun i => ⟨isoType (law i),(shape_type hd he _).mp ((c.entry i).shape.iso (iso i).some)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      obtain ⟨a⟩ := (isoType_eq_iff (law i) (law j)).mp (congrArg Subtype.val h)
      exact c.apart i j ⟨((iso i).some.trans a).trans (iso j).some.symm⟩
    · rintro ⟨t,ht⟩
      obtain ⟨a,rfl⟩ := Quotient.exists_rep t
      obtain ⟨i,⟨b⟩⟩ := c.complete _ ((shape_type hd he a).mpr ht)
      exact ⟨i,Subtype.ext ((isoType_eq_iff _ _).mpr ⟨(iso i).some.symm.trans b⟩)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

theorem profile_sum (d k h : ℕ) (hd : 0 < d) (hs : d+k+h+3 = 11) :
    profileCount (layers d (k+1) h) =
      Nat.card (Chain.FallTypes 0 d k) + Nat.card (Labels d (k+1) h) := by
  rw [← flat_card hd (Nat.succ_pos k) (by omega)]
  exact Chain.profile_fall d k h hs

theorem pilot_sum : profileCount [4,2,1,1,1,1,1] =
    Nat.card (Chain.FallTypes 0 4 1) + Nat.card (Labels 4 2 3) :=
  profile_sum 4 1 3 (by decide) (by decide)

end Gruppen2048.Flat
