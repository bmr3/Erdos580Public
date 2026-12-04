import Erdos580.RelativeWitness

namespace Erdos580.Screening
open GraphConnection

/-- The actual necessary arithmetic conditions for a normalized host,
using the proved lower/upper density bounds, the exact degree cap, and
ALL of the degree screens certified by RelativeRowsOK. -/
def exactCap (k f lam m : Nat) : Nat :=
  min (k-1) (max (f-1+lam) (ceilHalf ((k+1)*(f-2))-m)-1)

def Candidate (k f lam lo hi : Nat) (es : Edges) (m : Nat) : Prop :=
  lo ≤ m ∧ m ≤ hi ∧ k*k-2*m ≤ k*exactCap k f lam m ∧
    ∀ q ∈ degreeTests k es,
      Feasible k (k*k-2*m) (exactCap k f lam m) q.1 q.2.1 q.2.2

instance candidateDecidable (k f lam lo hi : Nat) (es : Edges) (m : Nat) :
    Decidable (Candidate k f lam lo hi es m) := by
  unfold Candidate
  infer_instance

def candidates (k f lam lo hi : Nat) (es : Edges) : List Nat :=
  (List.range (hi+1)).filter (fun m => decide (Candidate k f lam lo hi es m))

theorem mem_candidates_iff (k f lam lo hi : Nat) (es : Edges) (m : Nat) :
    m ∈ candidates k f lam lo hi es ↔ Candidate k f lam lo hi es m := by
  unfold candidates
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    exact ⟨by have hh := h.2.1; omega,h⟩

/-- The classification cannot discard an actual normalized counterexample
once all lower and upper bounds and the exact cap have been proved for it.
No numerical result or completeness of a Python enumeration is assumed. -/
theorem counterexample_mem_candidates {V : Type} [Fintype V] [DecidableEq V]
    {k : Nat} (es : Edges) (rs : List (RelativeRow k)) (hrows : RelativeRowsOK es rs)
    (G : SimpleGraph V) (X Y : Finset V) (hdis : Disjoint X Y)
    (f lam lo hi m : Nat) (hX : X.card=k) (hY : Y.card=k)
    (hE : 2*m+cutEdges G X Y=k*k)
    (hcap : ∀ y ∈ Y, cutDegree G X y≤exactCap k f lam m)
    (hdeg : ∀ v ∈ X, k≤(neighbors G v).card)
    (hlo : lo ≤ m) (hhi : m ≤ hi)
    (hfree : ¬ Contains G (pattern k es)) :
    m ∈ candidates k f lam lo hi es := by
  classical
  apply (mem_candidates_iff k f lam lo hi es m).mpr
  refine ⟨hlo,hhi,?_,?_⟩
  · have hc := cutEdges_degree_upper G X Y (exactCap k f lam m) hcap
    rw [hY,Nat.mul_comm] at hc
    have he : cutEdges G X Y = k*k-2*m := by omega
    rwa [he] at hc
  · intro q hq
    rcases q with ⟨a,b,D⟩
    by_contra hn
    exact hfree (degreeTests_sound es rs hrows G X Y hdis m
      (exactCap k f lam m) hX hY hE hcap hdeg a b D hq hn)

/-- A per-representative checked subset, rather than aggregate counts,
is enough to transport the possible density values into a residual
case list. The remaining task is to certify the hypotheses (lo, hi,
cap and structural exclusions) and solve the actual residual cases. -/
theorem counterexample_in_checked_residual {V : Type} [Fintype V] [DecidableEq V]
    {k : Nat} (es : Edges) (rs : List (RelativeRow k)) (hrows : RelativeRowsOK es rs)
    (G : SimpleGraph V) (X Y : Finset V) (hdis : Disjoint X Y)
    (f lam lo hi m : Nat) (hX : X.card=k) (hY : Y.card=k)
    (hE : 2*m+cutEdges G X Y=k*k)
    (hcap : ∀ y ∈ Y, cutDegree G X y≤exactCap k f lam m)
    (hdeg : ∀ v ∈ X, k≤(neighbors G v).card)
    (hlo : lo ≤ m) (hhi : m ≤ hi)
    (hfree : ¬ Contains G (pattern k es))
    (accepted : List Nat)
    (hchecked : ∀ j ∈ candidates k f lam lo hi es, j ∈ accepted) :
    m ∈ accepted :=
  hchecked m (counterexample_mem_candidates es rs hrows G X Y hdis
    f lam lo hi m hX hY hE hcap hdeg hlo hhi hfree)

#print axioms mem_candidates_iff
#print axioms counterexample_mem_candidates
#print axioms counterexample_in_checked_residual

/-- Apply the full degree screening theorem to a normalized graph,
rather than to an abstract edge count. The exact external cap follows
from the existing Lemma 4.1 bridge. The only numerical premises left
are the lower and upper density inequalities. -/
theorem normalized_counterexample_mem_candidates
    {k : Nat} (es : Edges) (rs : List (RelativeRow k)) (hrows : RelativeRowsOK es rs)
    (G : SimpleGraph (Fin (2*k)))
    (hL : (high G k).card=k)
    (hdeg : ∀ x ∈ high G k, (neighbors G x).card=k)
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)
    (A : Finset (Fin k)) (parent : Fin k → Fin k) (lam lo hi : Nat)
    (hparent : ∀ x, x ∉ A → parent x ∈ A ∧
      ∀ y, (pattern k es).Adj x y → y=parent x)
    (hleaves : ∀ p ∈ A, (Finset.univ.filter
      (fun x => x ∉ A ∧ parent x=p)).card ≤ lam)
    (hF : ((pattern k es).induce (A : Set (Fin k))).IsTree)
    (hf : 2≤A.card)
    (hreg : ∀ s ∉ high G k,
      RegularEquality (G.induce ((insert s (high G k) : Finset _) : Set _))
        ((pattern k es).induce (A : Set (Fin k))))
    (hfree : ¬ Contains G (pattern k es))
    (hlo : lo≤edgeCount (G.induce (high G k : Set (Fin (2*k)))))
    (hhi : edgeCount (G.induce (high G k : Set (Fin (2*k))))≤hi) :
    edgeCount (G.induce (high G k : Set (Fin (2*k)))) ∈
      candidates k A.card lam lo hi es := by
  classical
  let L := high G k
  let S := Lᶜ
  let m := edgeCount (G.induce (L : Set (Fin (2*k))))
  have hS : S.card=k := by
    dsimp [S]
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    change L.card=k at hL
    omega
  have hind' : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
    intro x hx y hy
    exact hind x y (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy)
  have hE : 2*m+cutEdges G L S=k*k :=
    (normalized_edge_counts G L k hL hdeg hind').1
  have hdeg' : ∀ v ∈ L, k≤(neighbors G v).card :=
    fun v hv => le_of_eq (hdeg v hv).symm
  have hcap : ∀ s ∈ S, cutDegree G L s≤exactCap k A.card lam m := by
    intro s hs
    have hs' : s ∉ L := Finset.mem_compl.mp hs
    have hsmall : (neighbors G s).card<k := by
      by_contra hn
      exact hs' ((mem_high_iff G k s).mpr (by omega))
    have hsplit := degree_split G L s
    have hLc : L.card = k := hL
    have hbase : cutDegree G L s ≤ L.card - 1 := by omega
    have hc := external_degree_cap_of_regular_equality G (pattern k es)
      A L s hs' parent lam hparent hleaves
      (by simpa only [Fintype.card_fin] using hdeg') hF hf hfree hbase
      (hreg s hs')
    have hc' : cutDegree G L s ≤ min (L.card - 1)
      (max (A.card - 1 + lam) (((L.card + 1) * (A.card - 2) + 1) / 2 - m) - 1) := hc
    rw [hLc] at hc'
    exact hc'
  have hdis : Disjoint L S := by
    apply Finset.disjoint_left.mpr
    intro x hx hxS
    exact (Finset.mem_compl.mp hxS) hx
  exact counterexample_mem_candidates es rs hrows G L S
    hdis A.card lam lo hi m hL hS hE hcap hdeg' hlo hhi hfree

#print axioms normalized_counterexample_mem_candidates

end Erdos580.Screening
