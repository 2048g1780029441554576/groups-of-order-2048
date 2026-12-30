module
public import Gruppen2048.FlatWTable

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Forest

structure Job where
  pass : ℕ → Prop
  test : ∀ i, Decidable (pass i)
  price : ℕ → ℕ
attribute [instance] Job.test

def Tables.vertices (d : Tables) : Job := ⟨d.okTree,fun _ => inferInstance,fun _ => 0⟩
def Tables.loops (d : Tables) : Job := ⟨d.okLink,fun _ => inferInstance,fun _ => 0⟩
def Tables.routes (d : Tables) : Job := ⟨d.okPaths,fun _ => inferInstance,d.weight⟩

namespace Job
variable (j : Job)
def Band (lo n cost : ℕ) :=
  (∀ i : Fin n, j.pass (lo+i.val)) ∧ summ (fun i => j.price (lo+i)) n = cost
instance (lo n cost : ℕ) : Decidable (j.Band lo n cost) := by unfold Band;infer_instance

theorem Band.proj {j : Job} {lo n cost i} (h : j.Band lo n cost) (h₁ : lo ≤ i)
    (h₂ : i < lo+n) : j.pass i := by
  have he := h.1 ⟨i-lo,by omega⟩
  simpa only [Nat.add_sub_of_le h₁] using he

theorem summ_add (f : ℕ → ℕ) (lo a b : ℕ) :
    summ (fun i => f (lo+i)) (a+b) =
      summ (fun i => f (lo+i)) a + summ (fun i => f (lo+a+i)) b := by
  induction b with
  | zero => simp [summ]
  | succ b ih =>
    rw [Nat.add_succ,summ,ih]
    simp only [summ,Nat.add_assoc]

theorem Band.join {j : Job} {lo a b m n : ℕ}
    (h : j.Band lo a m) (k : j.Band (lo+a) b n) : j.Band lo (a+b) (m+n) := by
  refine ⟨?_,by rw [summ_add,h.2,k.2]⟩
  intro i
  by_cases hi : i.val < a
  · exact h.proj (by omega) (by omega)
  exact k.proj (by omega) (by omega)

theorem Band.all {j : Job} {n cost} (h : j.Band 0 n cost) :
    (∀ i, i < n → j.pass i) ∧ summ j.price n = cost :=
  ⟨fun i hi => h.proj (Nat.zero_le _) (by omega),by simpa using h.2⟩

end Job
end Forest
end Gruppen2048.Flat.V
