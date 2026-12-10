import Erdos580.CoreExtension
import Erdos580.CoreCircumference
import Erdos580.LongPathFinish

namespace Erdos580.Target35Kernel
open Erdos580
open Erdos580.GraphConnection

/-- A core map into an ordinary path is sufficient. All omitted vertices
must have their unique possible parent in the mapped core. -/
theorem path_core_embedding {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (L : Finset V) (A : Finset W) {c : Nat}
    (p : W → Fin c) (z : Fin c → (L : Set V))
    (hpath : PathSequence (G.induce (L : Set V)) z)
    (hcore : LeafCore T A)
    (hdeg : ∀ v ∈ L, Fintype.card W ≤ (neighbors G v).card)
    (hi : ∀ u ∈ A, ∀ v ∈ A, p u = p v → u = v)
    (he : ∀ u ∈ A, ∀ v ∈ A, T.Adj u v →
      (p u).val + 1 = (p v).val ∨ (p v).val + 1 = (p u).val) :
    Contains G T := by
  apply contains_of_induced_core G T A L hcore hdeg
  refine ⟨fun u => z (p u.val), ?_, ?_⟩
  · intro u v huv
    exact Subtype.ext (hi u.val u.property v.val v.property (hpath.1 huv))
  · intro u v huv
    have h := he u.val u.property v.val v.property huv
    rcases h with h | h
    · exact hpath.2 _ _ h
    · exact (G.induce (L : Set V)).symm (hpath.2 _ _ h)

/-- A cycle supplies a path on its vertices. This is independent of k,
circumference, and the particular shape of the original tree. -/
theorem cycle_core_embedding {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (T : SimpleGraph W)
    (L : Finset V) (A : Finset W) {c : Nat} (hc : 0 < c)
    (p : W → Fin c) (z : Fin c → (L : Set V))
    (hcycle : CycleSequence (G.induce (L : Set V)) hc z)
    (hcore : LeafCore T A)
    (hdeg : ∀ v ∈ L, Fintype.card W ≤ (neighbors G v).card)
    (hi : ∀ u ∈ A, ∀ v ∈ A, p u = p v → u = v)
    (he : ∀ u ∈ A, ∀ v ∈ A, T.Adj u v →
      (p u).val + 1 = (p v).val ∨ (p v).val + 1 = (p u).val) :
    Contains G T :=
  path_core_embedding G T L A p z hcycle.1 hcore hdeg hi he

/-- Directly check a proposed finite path core, with explicit parents for
every omitted vertex. The input is not assumed to be a tree. -/
def PathCoreCertificate (k c : Nat) (es : List (Nat × Nat))
    (A : Finset (Fin k)) (parent : Fin k → Fin k) (p : Fin k → Fin c) : Prop :=
  (∀ u, u ∉ A → parent u ∈ A ∧ ∀ v, (pattern k es).Adj u v → v = parent u) ∧
  (∀ u ∈ A, ∀ v ∈ A, p u = p v → u = v) ∧
  (∀ u ∈ A, ∀ v ∈ A, (pattern k es).Adj u v →
    (p u).val + 1 = (p v).val ∨ (p v).val + 1 = (p u).val)

instance pathCoreCertificateDecidable (k c : Nat) (es : List (Nat × Nat))
    (A : Finset (Fin k)) (parent : Fin k → Fin k) (p : Fin k → Fin c) :
    Decidable (PathCoreCertificate k c es A parent p) := by
  unfold PathCoreCertificate
  infer_instance

theorem path_core_certificate_sound (k c : Nat) (es : List (Nat × Nat))
    (A : Finset (Fin k)) (parent : Fin k → Fin k) (p : Fin k → Fin c)
    (hcert : PathCoreCertificate k c es A parent p)
    (G : SimpleGraph (Fin (2*k))) (L : Finset (Fin (2*k)))
    (hdeg : ∀ v ∈ L, k ≤ (neighbors G v).card)
    (z : Fin c → (L : Set (Fin (2*k))))
    (hpath : PathSequence (G.induce (L : Set (Fin (2*k)))) z) :
    Contains G (pattern k es) := by
  apply path_core_embedding G (pattern k es) L A p z hpath
  · intro u hu
    exact ⟨parent u, (hcert.1 u hu).1, (hcert.1 u hu).2⟩
  · simpa only [Fintype.card_fin] using hdeg
  · exact hcert.2.1
  · exact hcert.2.2

/-- Restrict a path to a prefix, without importing any certificate module. -/
theorem path_prefix_general {V : Type*} (G : SimpleGraph V) {d n : Nat}
    (h : d ≤ n) (z : Fin n → V) (hz : PathSequence G z) :
    PathSequence G (z ∘ Fin.castLE h) := by
  refine ⟨hz.1.comp (Fin.castLE_injective h), ?_⟩
  intro i j hij
  exact hz.2 (Fin.castLE h i) (Fin.castLE h j) hij

#print axioms path_prefix_general

/-- The degree and path proof works at every longer circumference, not
just the particular length used to construct the certificate. -/
theorem path_core_certificate_long_cycle (k d c : Nat) (hdc : d ≤ c)
    (es : List (Nat × Nat)) (A : Finset (Fin k))
    (parent : Fin k → Fin k) (p : Fin k → Fin d)
    (hcert : PathCoreCertificate k d es A parent p)
    (G : SimpleGraph (Fin (2*k))) (L : Finset (Fin (2*k)))
    (hdeg : ∀ v ∈ L, k ≤ (neighbors G v).card)
    (hc : 0 < c) (z : Fin c → (L : Set (Fin (2*k))))
    (hcycle : CycleSequence (G.induce (L : Set (Fin (2*k)))) hc z) :
    Contains G (pattern k es) :=
  path_core_certificate_sound k d es A parent p hcert G L hdeg
    (z ∘ Fin.castLE hdc) (path_prefix_general _ hdc z hcycle.1)

/-- One nontrivial caterpillar at order 17, with a 9-vertex spine.
This is a pilot, not an assertion about its historical inventory index. -/
def pathPilotEdges : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),
    (0,9),(1,10),(2,11),(3,12),(4,13),(5,14),(6,15),(8,16)]

def pathPilotCore : Finset (Fin 17) := {0,1,2,3,4,5,6,7,8}
def pathPilotParent (u : Fin 17) : Fin 17 :=
  if u.val = 16 then 8 else ⟨u.val % 9, by have h := Nat.mod_lt u.val (by decide : 0 < 9); omega⟩
def pathPilotMap (u : Fin 17) : Fin 9 := ⟨u.val % 9, Nat.mod_lt _ (by decide)⟩

theorem pathPilot_ok :
    PathCoreCertificate 17 9 pathPilotEdges pathPilotCore pathPilotParent pathPilotMap := by
  decide +kernel

theorem pathPilot_contains (G : SimpleGraph (Fin 34)) (L : Finset (Fin 34))
    (hdeg : ∀ v ∈ L, 17 ≤ (neighbors G v).card)
    (c : Nat) (hc : 0 < c) (hd : 9 ≤ c)
    (z : Fin c → (L : Set (Fin 34)))
    (hz : CycleSequence (G.induce (L : Set (Fin 34))) hc z) :
    Contains G (pattern 17 pathPilotEdges) :=
  path_core_certificate_long_cycle 17 9 c hd pathPilotEdges pathPilotCore
    pathPilotParent pathPilotMap pathPilot_ok G L hdeg hc z hz

#print axioms path_core_embedding
#print axioms cycle_core_embedding
#print axioms path_core_certificate_sound
#print axioms path_core_certificate_long_cycle
#print axioms pathPilot_ok
#print axioms pathPilot_contains
#print axioms Erdos580.Screening.normalized_pathShape_contains

end Erdos580.Target35Kernel
