module
public import Gruppen2048.FlatVBookDef
public import Gruppen2048.FlatVQuick

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

abbrev Addr (i : Index) := Fin (book i).len

def actionImg (i : Index) (n : Addr i) := face i ((book i).tagAt n)
def baseSq (i : Index) (n : Addr i) :=
  fromNum i (seed (ledger i) ((book i).tagAt n)-1)

def AllQuick (i : Index) := ∀ n : Addr i, Quick (actionImg i n)
instance (i : Index) : Decidable (AllQuick i) := by unfold AllQuick;infer_instance

theorem quick0 : AllQuick ⟨0,false,false⟩ := by decide +kernel
#print axioms Quick.result
#print axioms quick0
end Gruppen2048.Flat.V
