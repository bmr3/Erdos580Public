import Erdos580.Checker
namespace Erdos580.Refutation
def readRows (chunks : List String) : Option (List (List Nat)) :=
  (chunks.flatMap (fun s => s.splitOn "\n")).mapM (fun row =>
    (row.splitOn " ").mapM String.toNat?)
def readSets (chunks : List String) : Option (Array (Finset Nat)) := do
  let rows ← readRows chunks
  pure (rows.map (fun row => (row.drop 1).toFinset)).toArray
def packedStep (cs gs : Array (Finset Nat)) (stack : List Cert)
    (row : List Nat) : Option (List Cert) :=
  match row with
  | [0,i] => do
    let f ← cs[i]?
    pure (Cert.conflict f :: stack)
  | 1::indices => do
    let groups ← indices.mapM (fun i => gs[i]?)
    pure (Cert.bound groups :: stack)
  | [2,v,i] => do
    let f ← cs[i]?
    match stack with
    | next::rest => pure (Cert.drop v f next :: rest)
    | _ => none
  | [3,v] =>
    match stack with
    | no::yes::rest => some (Cert.split v yes no :: rest)
    | _ => none
  | _ => none
def decodePacked (cs gs : Array (Finset Nat)) (program : List String) : Option Cert := do
  let rows ← readRows program
  let stack ← rows.foldlM (packedStep cs gs) []
  match stack with
  | [cert] => some cert
  | _ => none
def checkedPacked (cs gs : Array (Finset Nat)) (U : Finset Nat)
    (target : Nat) (program : List String) : Bool :=
  match decodePacked cs gs program with
  | some cert => check cs.toList target ∅ U cert
  | none => false
theorem packed_unsat (cs gs : Array (Finset Nat)) (U : Finset Nat)
    (target : Nat) (program : List String)
    (h : checkedPacked cs gs U target program = true)
    (X : Finset Nat) (hX : X ⊆ U) (hsize : target ≤ X.card)
    (havoid : Avoid cs.toList X) : False := by
  cases hd : decodePacked cs gs program with
  | none => simp [checkedPacked, hd] at h
  | some cert =>
    have hc : check cs.toList target ∅ U cert = true := by
      simpa [checkedPacked, hd] using h
    exact checked_unsat cs.toList U target cert hc X hX hsize havoid
end Erdos580.Refutation
