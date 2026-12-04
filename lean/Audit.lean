import Erdos580
open Erdos580.Refutation
def sampleClauses : Clauses := [({0,1} : Finset Nat)]
def sampleUniverse : Finset Nat := {0,1}
def sampleCert : Cert := .bound [sampleUniverse]
theorem sampleChecked : check sampleClauses 2 ∅ sampleUniverse sampleCert = true := by decide
theorem sampleUnsat (X : Finset Nat) (hX : X ⊆ sampleUniverse) (hsize : 2 ≤ X.card) (havoid : Avoid sampleClauses X) : False :=
  checked_unsat sampleClauses sampleUniverse 2 sampleCert sampleChecked X hX hsize havoid
#print axioms Erdos580.free_neighbor
#print axioms Erdos580.common_neighbor
#print axioms Erdos580.Refutation.sound
#print axioms Erdos580.Refutation.check_sound
#print axioms sampleUnsat
#check Erdos580.Target27
