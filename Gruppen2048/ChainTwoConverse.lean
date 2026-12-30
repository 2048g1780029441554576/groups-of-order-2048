module

public import Gruppen2048.ChainTwoShape

/-! # Welche Daten vorkommen

Es sei t ≠ 1 im letzten Term der Reihe von Q (Schichten d, e, 1^h mit h ≥ 1). Eine Erweiterung G zu (Q,a,j) hat
genau dann die Schichten d, e, 1^(h+2) und liegt in Fall II, wenn es ein g mit a(g) = 1 gibt, dessen Quadrat in der
skalaren Erweiterung nicht mit t vertauscht. Diese Bedingung schließt den Typ [d,e,2,1] aus. -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat

open scoped commutatorElement

variable {G Q : Type} [Group G] [Group Q] {a : Base Q} {d e h m : ℕ}

theorem Base.square (a : Base Q) (g : Q) : a.c (g^2) = 0 := by
  rw [sq,a.mul]; exact CharTwo.add_self_eq_zero _

theorem Base.comm (a : Base Q) (x y : Q) : a.c ⁅x,y⁆ = 0 := by
  rw [commutatorElement_def,a.mul,a.mul,a.mul,a.inv,a.inv]
  linear_combination (a.c x + a.c y) * (by decide : (2:F) = 0)

theorem Base.series_zero (a : Base Q) {x : Q} {i : ℕ} (hi : 1 ≤ i) (hx : x ∈ series Q i) : a.c x = 0 := by
  let K : Subgroup Q := {
    carrier := {x | a.c x = 0}
    one_mem' := a.one
    mul_mem' := fun {x y} hx hy => by change a.c _ = 0; rw [a.mul,show a.c x = 0 from hx,show a.c y = 0 from hy,add_zero]
    inv_mem' := fun {x} hx => (a.inv x).trans hx }
  have h : series Q 1 ≤ K := by
    rw [series_succ]
    refine sup_le ((Subgroup.closure_le _).mpr ?_) (Subgroup.commutator_le.mpr fun x _ y _ => a.comm x y)
    rintro _ ⟨x,_,rfl⟩
    exact a.square x
  exact h (series_antitone hi hx)

namespace Base.Projection

variable (b : a.Projection G)

theorem still {x : G} (hx : a.c (b.p x) = 0) (i j) : x * b.z i j = b.z i j * x := by
  rw [b.flip,hx,zero_mul,add_zero]

theorem comm_zero {x y : G} (h : ⁅x,y⁆ = 1) : x*y = y*x := commutatorElement_eq_one_iff_mul_comm.mp h

/-- Der entscheidende Kommutator hängt nur von der oberen Koordinate von [T,g] ab. -/
theorem lift_square {T g : G} (hg : a.c (b.p g) = 1) {i j} (hk : ⁅T,g⁆ = b.z i j) : ⁅T,g^2⁆ = b.z 0 i := by
  have h1 : ⁅T,g^2⁆ = ⁅T,g⁆ * (g * ⁅T,g⁆ * g⁻¹) := by simp only [commutatorElement_def,sq]; group
  rw [h1,hk,b.flip,mul_inv_cancel_right,b.add,hg,one_mul,CharTwo.add_self_eq_zero,← add_assoc,
    CharTwo.add_self_eq_zero,zero_add]

theorem order_two (T : G) (hT : a.c (b.p T) = 0) {g : G} (hg : a.c (b.p g) = 1) {i j u v} (hk : ⁅T,g⁆ = b.z i j)
    (hs : T^2 = b.z u v) : u = 0 := by
  have h1 : ⁅T^2,g⁆ = 1 := by
    have e1 : T * g = b.z i j * (g * T) := by rw [← hk,commutatorElement_def]; group
    rw [commutatorElement_eq_one_iff_mul_comm]
    calc T^2*g = T*(T*g) := by rw [sq,mul_assoc]
      _ = T * (b.z i j * (g*T)) := by rw [e1]
      _ = b.z i j * ((T*g)*T) := by rw [← mul_assoc,b.still hT,mul_assoc,mul_assoc]
      _ = b.z i j * (b.z i j * (g*T) * T) := by rw [e1]
      _ = g*T^2 := by rw [mul_assoc (b.z i j) (g*T),b.add_right,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,b.identity,one_mul,mul_assoc,sq]
  rw [hs] at h1
  have h2 := b.tail_comm g u v
  rw [← commutatorElement_inv,h1,inv_one,hg,one_mul,← b.identity] at h2
  exact (b.inj h2).2.symm

variable [Finite G] [Finite Q]

/-- Hinrichtung: die Bedingung erzwingt Profil und Fall II. -/
theorem shape_of_rise (hq : PC.HasShape Q (d::e::List.replicate h 1)) (h1 : 1 ≤ h) (hs : Skip Q 2) {T g : G}
    (ht : b.p T ∈ series Q (h+1)) (hg : a.c (b.p g) = 1) (hn : ⁅T,g^2⁆ ≠ 1) :
    Flat.Shape G d e h ∧ b.Fits (h+2) := by
  have qb : series Q (h+2) = ⊥ := hq.series_eq_bot (by simp)
  have hgg : a.c (b.p (g^2)) = 0 := by rw [map_pow]; exact a.square _
  obtain ⟨T',hT',e1⟩ := (Subgroup.mem_map.mp (by rw [series_map b.p b.surj]; exact ht :
    b.p T ∈ (series G (h+1)).map b.p))
  obtain ⟨r,s,e2⟩ := b.fibres e1.symm
  have ca : a.c (b.p T') = 0 := by rw [e1]; exact a.series_zero (by omega) ht
  have hn' : ⁅T',g^2⁆ ≠ 1 := by
    intro hh
    refine hn (commutatorElement_eq_one_iff_mul_comm.mpr ?_)
    rw [e2,mul_assoc,comm_zero hh,← mul_assoc,← b.still hgg,mul_assoc]
  have hk0 : b.p ⁅T',g⁆ = 1 := by
    have h2 : b.p ⁅T',g⁆ ∈ series Q (h+2) := by
      rw [map_commutatorElement,e1]; exact br_mem ht _
    rwa [qb,Subgroup.mem_bot] at h2
  obtain ⟨i,j,hk⟩ := b.cover _ hk0
  have hi : i = 1 := by
    refine (scalar_cases i).resolve_left fun h0 => hn' ?_
    rw [b.lift_square hg hk,h0,b.identity]
  subst hi
  have m1 : b.z 1 j ∈ series G (h+2) := hk ▸ br_mem hT' g
  have m2 : b.z 0 1 ∈ series G (h+3) := by
    have h3 := br_mem m1 g
    rw [← commutatorElement_inv,b.tail_comm,hg,one_mul] at h3
    exact inv_mem_iff.mp h3
  have m3 (t) : b.z 0 t ∈ series G (h+3) := by
    rcases scalar_cases t with rfl | rfl
    · rw [b.identity]; exact one_mem _
    · exact m2
  have hle : series G (h+3) ≤ series G (h+2) := series_antitone (Nat.le_succ _)
  have m4 (u v) : b.z u v ∈ series G (h+2) := by
    rcases scalar_cases u with rfl | rfl
    · exact hle (m3 v)
    · have : b.z 1 v = b.z 1 j * b.z 0 (j+v) := by
        rw [b.add,add_zero,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
      rw [this]; exact mul_mem m1 (hle (m3 _))
  have k2 : b.p.ker = series G (h+2) := by
    refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨u,v,rfl⟩ := b.cover x hx; exact m4 u v
    · have h4 := Subgroup.mem_map_of_mem b.p hx
      rwa [series_map b.p b.surj,qb,Subgroup.mem_bot] at h4
  have k3 : ∀ x ∈ series G (h+3), ∃ t, x = b.z 0 t := by
    let K : Subgroup G := {
      carrier := {x | ∃ t, x = b.z 0 t}
      one_mem' := ⟨0,b.identity.symm⟩
      mul_mem' := by rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩; exact ⟨s+t,by rw [b.add,add_zero]⟩
      inv_mem' := by rintro _ ⟨t,rfl⟩; exact ⟨t,inv_eq_of_mul_eq_one_right (by rw [b.add,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,b.identity])⟩ }
    have : series G (h+3) ≤ K := by
      rw [series_succ,← k2]
      refine sup_le ((Subgroup.closure_le _).mpr ?_) (Subgroup.commutator_le.mpr fun x hx y _ => ?_)
      · rintro _ ⟨x,hx,rfl⟩
        obtain ⟨u,v,rfl⟩ := b.cover x hx
        exact ⟨0,(b.square u v).trans b.identity.symm⟩
      · obtain ⟨u,v,rfl⟩ := b.cover x hx
        refine ⟨a.c (b.p y) * u,?_⟩
        rw [← commutatorElement_inv,b.tail_comm]
        exact inv_eq_of_mul_eq_one_right (by rw [b.add,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,b.identity])
    exact this
  have k4 : series G (h+4) = ⊥ := by
    rw [eq_bot_iff,series_succ]
    refine sup_le ((Subgroup.closure_le _).mpr ?_) (Subgroup.commutator_le.mpr fun x hx y _ => ?_)
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨t,rfl⟩ := k3 x hx
      exact b.square _ _
    · obtain ⟨t,rfl⟩ := k3 x hx
      exact commutatorElement_eq_one_iff_mul_comm.mpr (b.central _ _).symm
  have fits : b.Fits (h+2) := ⟨k2,m3,fun t ht => by
    obtain ⟨s,hs⟩ := k3 _ ht
    exact absurd (b.inj hs).1 one_ne_zero⟩
  have c2 : Nat.card b.p.ker = 4 := by
    let f : F × F → b.p.ker := fun x => ⟨b.z x.1 x.2,b.ker _ _⟩
    have hf : Function.Bijective f := ⟨fun x y hh => Prod.ext (b.inj (congrArg Subtype.val hh)).1 (b.inj (congrArg Subtype.val hh)).2,
      fun x => by obtain ⟨u,v,hh⟩ := b.cover _ x.property; exact ⟨(u,v),Subtype.ext hh.symm⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_prod,Nat.card_zmod]
  have c3 : Nat.card (series G (h+3)) = 2 := by
    let f : F → series G (h+3) := fun t => ⟨b.z 0 t,m3 t⟩
    have hf : Function.Bijective f := ⟨fun x y hh => (b.inj (congrArg Subtype.val hh)).2,
      fun x => by obtain ⟨u,hh⟩ := k3 _ x.property; exact ⟨u,Subtype.ext hh.symm⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_zmod]
  let q := QuotientGroup.quotientKerEquivOfSurjective b.p b.surj
  have hq' : PC.HasShape (G ⧸ b.p.ker) (d::e::List.replicate h 1) := hq.iso q.symm
  have hd (i) (hi : i ≤ h+2) : ((layers d e h).drop i).sum = ((d::e::List.replicate h 1).drop i).sum + 2 := by
    rw [show layers d e h = (d::e::List.replicate h 1) ++ [1,1] by
      simp only [layers,List.cons_append,List.replicate_add]; rfl,
      List.drop_append_of_le_length (by simpa using hi),List.sum_append]
    rfl
  have shape : PC.HasShape G (layers d e h) := by
    intro i
    rcases Nat.lt_or_ge i (h+3) with hi | hi
    · have hi : i ≤ h+2 := by omega
      have h5 := series_quotient_card_mul (N := b.p.ker) (i := i) (by rw [k2]; exact series_antitone hi)
      rw [← h5,hq' i,c2,hd i hi,pow_add]; rfl
    · rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · rw [c3,show (layers d e h).drop (h+3) = [1] by
          rw [show layers d e h = (d::e::List.replicate (h+1) 1) ++ [1] by
            simp only [layers,List.cons_append,List.replicate_succ' (n := h+1)]]
          exact List.drop_left' (by simp)]
        rfl
      · have : (layers d e h).drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
        rw [this,series_stays (by omega : h+4 ≤ i) k4]; simp
  refine ⟨⟨shape,fun x hx => ?_⟩,fits⟩
  have hx' : b.p x ∈ series Q 2 := by
    rw [← series_map b.p b.surj]; exact Subgroup.mem_map_of_mem _ hx
  rcases Nat.eq_or_lt_of_le h1 with e0 | h2
  · subst e0
    have hxx : b.p (x^2) = 1 := by
      have := sq_mem hx'
      rwa [qb,Subgroup.mem_bot,← map_pow] at this
    obtain ⟨u,v,hu⟩ := b.cover _ hxx
    have hc : b.p ⁅x,g⁆ = 1 := by
      have := br_mem hx' (b.p g)
      rwa [qb,Subgroup.mem_bot,← map_commutatorElement] at this
    obtain ⟨i,j,hi⟩ := b.cover _ hc
    have := b.order_two x (a.series_zero (by omega) hx') hg hi hu
    subst this
    rw [hu]; exact m3 v
  · have h3 : b.p (x^2) ∈ (series G 4).map b.p := by
      rw [series_map b.p b.surj,map_pow]; exact hs _ hx'
    obtain ⟨y,hy,e3⟩ := Subgroup.mem_map.mp h3
    obtain ⟨u,v,e4⟩ := b.fibres e3.symm
    rw [e4]
    exact mul_mem (series_antitone (by omega : 4 ≤ h+2) (m4 u v)) hy

omit [Finite Q] in
/-- Rückrichtung: in jeder Gruppe des Falls II gibt es ein solches g, zu jedem T oberhalb der letzten beiden Schichten. -/
theorem rise_of_fits (hf : b.Fits (h+2)) (n : Ends G (h+2)) (l : Line G (h+1)) (h1 : 1 ≤ h) (hs : Skip G 2) {T : G}
    (ht : T ∈ series G (h+1)) (nt : T ∉ series G (h+2)) : ∃ g, a.c (b.p g) = 1 ∧ ⁅T,g^2⁆ ≠ 1 := by
  obtain ⟨x,hx⟩ := l.br_out n.last (hs.later (by omega)) ht nt
  have hker (y : G) : b.p ⁅T,y⁆ = 1 := by
    have h2 : ⁅T,y⁆ ∈ b.p.ker := by rw [hf.ker']; exact br_mem ht y
    exact h2
  obtain ⟨w,_,hw⟩ := a.cosets
  obtain ⟨g,hg⟩ := b.surj (w 1)
  have hg1 : a.c (b.p g) = 1 := by rw [hg,hw]
  have fin {y : G} (hy : a.c (b.p y) = 1) (hh : ⁅T,y⁆ ∉ series G (h+3)) : ⁅T,y^2⁆ ≠ 1 := by
    obtain ⟨i,j,hi⟩ := b.cover _ (hker y)
    rcases scalar_cases i with rfl | rfl
    · exact absurd (hi ▸ hf.tail j) hh
    · rw [b.lift_square hy hi]
      exact fun e => one_ne_zero (b.inj (e.trans b.identity.symm)).2
  rcases scalar_cases (a.c (b.p x)) with h0 | h0
  · by_cases hh : ⁅T,g⁆ ∈ series G (h+3)
    · refine ⟨x*g,by rw [map_mul,a.mul,h0,hg1,zero_add],fin (by rw [map_mul,a.mul,h0,hg1,zero_add]) fun h2 => hx ?_⟩
      have e1 : ⁅T,x*g⁆ = ⁅T,x⁆ * (x * ⁅T,g⁆ * x⁻¹) := by simp only [commutatorElement_def]; group
      rw [e1] at h2
      exact ((series G (h+3)).mul_mem_cancel_right ((inferInstance : (series G (h+3)).Normal).conj_mem _ hh x)).mp h2
    · exact ⟨g,hg1,fin hg1 hh⟩
  · exact ⟨x,h0,fin h0 hx⟩

/-- Der Kommutator in der skalaren Erweiterung. -/
theorem pair_iff {j : Q → Q → F} (r : Base.Reads b j) {T y : G} (hT : a.c (b.p T) = 0) (hy : a.c (b.p y) = 0)
    (hc : b.p T * b.p y = b.p y * b.p T) (hu : ∃ i, ⁅T,y⁆ = b.z 0 i) :
    ⁅T,y⁆ ≠ 1 ↔ j (b.p T) (b.p y) + j (b.p y) (b.p T) = 1 := by
  have e1 := r.score_mul T y hT hy
  have e2 := r.score_mul y T hy hT
  obtain ⟨i,hi⟩ := hu
  have e3 : T*y = b.z 0 i * (y*T) := by rw [← hi,commutatorElement_def]; group
  obtain ⟨u,hu⟩ := (r.coords (y*T)).choose_spec
  have e4 : r.score (T*y) = i + r.score (y*T) := by
    apply r.score_eq (i := u)
    have : b.p (T*y) = b.p (y*T) := by rw [map_mul,map_mul,hc]
    rw [this,e3]
    conv_lhs => rw [hu]
    rw [b.add_right,zero_add]; rfl
  have e5 : j (b.p T) (b.p y) + j (b.p y) (b.p T) = i := by
    rw [e4,e2] at e1
    linear_combination (-1) * e1 + j (b.p y) (b.p T) * (by decide : (2:F) = 0)
  rw [e5,hi]
  constructor
  · intro hh; exact (scalar_cases i).resolve_left fun h0 => hh (by rw [h0,b.identity])
  · rintro rfl hh; exact one_ne_zero (b.inj (hh.trans b.identity.symm)).2

end Base.Projection
end Gruppen2048.Chain.Two
