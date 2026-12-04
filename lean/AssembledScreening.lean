import GeneratedEquality.All
import Erdos580.ScreeningSound
import Erdos580.CoreExtension
import Erdos580.RootedWitness

namespace Erdos580.Screening
open GraphConnection
open Erdos580.GeneratedEquality

/-- The weaker upper endpoint that was verified row by row to retain
exactly the original residual lists. -/
def divisibleUpper (k f : Nat) : Nat :=
  if f-1 ∣ k then k*(f-2)/2 else (k*(f-2)-1)/2

/-- No exceptional equality construction is needed in the nondivisible
case; in the divisible case keep the nonstrict Erdős–Sós bound. -/
theorem normalized_core_upper_through13 {k : Nat} (hk : 2 ≤ k)
    (h13 : k ≤ 13) (G : SimpleGraph (Fin (2*k)))
    (T : SimpleGraph (Fin k)) (A : Finset (Fin k))
    (hL : (high G k).card = k)
    (hcore : LeafCore T A)
    (hF : (T.induce (A : Set (Fin k))).IsTree)
    (hf : 2 ≤ A.card)
    (hstar : ¬ ∃ p, ∀ u v, (T.induce (A : Set (Fin k))).Adj u v → u=p ∨ v=p)
    (hfree : ¬ Contains G T) :
    edgeCount (G.induce (high G k : Set (Fin (2*k)))) ≤ divisibleUpper k A.card := by
  classical
  let L := high G k
  let F := T.induce (A : Set (Fin k))
  let H := G.induce (L : Set (Fin (2*k)))
  have hfc : Fintype.card (A : Set (Fin k)) = A.card := by simp
  have hLc : Fintype.card (L : Set (Fin (2*k))) = k := by
    calc
      Fintype.card (L : Set (Fin (2*k))) = L.card := by simp
      _ = k := hL
  have hf13 : A.card ≤ 13 := by
    have hc := Finset.card_le_univ A
    simp only [Fintype.card_fin] at hc
    omega
  have hno : ¬ Contains H F := high_core_free k k G T A le_rfl hcore hfree
  have hn : 0 < Fintype.card (L : Set (Fin (2*k))) := by omega
  have hb := tree_free_edge_bound F hF (by simpa only [hfc] using hf) H hn hno
  rw [← edgeCount_eq_ncard,hfc,hLc] at hb
  change edgeCount H ≤ divisibleUpper k A.card
  unfold divisibleUpper
  split
  · have hb' : 2 * edgeCount H ≤ k * (A.card - 2) := by
      simpa only [Nat.mul_comm (A.card - 2) k] using hb
    omega
  · rename_i hnd
    have hnd' : ¬ (Fintype.card (A : Set (Fin k))-1) ∣ Fintype.card (L : Set (Fin (2*k))) := by
      simpa only [hfc,hLc] using hnd
    have hs := strict_density_through13_of_nondvd F hF (by simpa only [hfc] using hf) (by simpa only [hfc] using hf13) H hn hno hstar hnd'
    rw [hfc,hLc] at hs
    have hs' : 2 * edgeCount H < k * (A.card - 2) := by
      simpa only [Nat.mul_comm (A.card - 2) k] using hs
    omega

/-- The exact equality-based screening now applies without a regularity
hypothesis or supplied lower/upper density estimates. Basic peeling
inequalities are included directly in the conclusion. The only
target-specific hypotheses are the checked core and reduction layouts. -/
theorem normalized_candidate_through13 {k : Nat}
    (hk : 2 ≤ k) (h13 : k ≤ 13)
    (es : Edges) (rs bs : List (RelativeRow k))
    (hrows : RelativeRowsOK es rs) (hbase : BasePeelingRowsOK es bs)
    (G : SimpleGraph (Fin (2*k)))
    (hL : (high G k).card = k)
    (hdeg : ∀ x ∈ high G k, (neighbors G x).card = k)
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)
    (hT : (pattern k es).IsTree)
    (A : Finset (Fin k)) (parent : Fin k → Fin k) (lam : Nat)
    (hparent : ∀ x, x ∉ A → parent x ∈ A ∧
      ∀ y, (pattern k es).Adj x y → y=parent x)
    (hleaves : ∀ p ∈ A, (Finset.univ.filter
      (fun x => x ∉ A ∧ parent x=p)).card ≤ lam)
    (hF : ((pattern k es).induce (A : Set (Fin k))).IsTree)
    (hf : 2 ≤ A.card)
    (hstar : ¬ ∃ p, ∀ u v, ((pattern k es).induce (A : Set (Fin k))).Adj u v → u=p ∨ v=p)
    (hfree : ¬ Contains G (pattern k es)) :
    let m := edgeCount (G.induce (high G k : Set (Fin (2*k))))
    m ∈ candidates k A.card lam (2*k+1) (divisibleUpper k A.card) es ∧
      ∀ q ∈ basePeelingTests k es, k*k-2*m+q.1*q.2 ≤ k*(q.1+q.2) := by
  classical
  let L := high G k
  let S := Lᶜ
  let m := edgeCount (G.induce (L : Set (Fin (2*k))))
  have hS : S.card = k := by
    dsimp [S]
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    change L.card = k at hL
    omega
  have hd : Disjoint L S := by
    apply Finset.disjoint_left.mpr
    intro x hx hxS
    exact (Finset.mem_compl.mp hxS) hx
  have hind' : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y :=
    fun x hx y hy => hind x y (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy)
  have counts := normalized_edge_counts G L k hL hdeg hind'
  have hm : m+edgeCount G=k*k := by
    have h := counts.2
    change edgeCount G+m=k*k at h
    omega
  have hx : ∃ x, k ≤ (neighbors G x).card := by
    have hp : 0 < L.card := by
      change L.card = k at hL
      omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
    exact ⟨x,le_of_eq (hdeg x hx).symm⟩
  have hlo := lower_m_through13 k m hk h13 G (pattern k es) hT hfree hm hx
  have hcore : LeafCore (pattern k es) A := by
    intro x hx
    exact ⟨parent x,(hparent x hx).1,(hparent x hx).2⟩
  have hhi := normalized_core_upper_through13 hk h13 G (pattern k es) A hL hcore hF hf hstar hfree
  have hf13 : A.card ≤ 13 := by
    have hc := Finset.card_le_univ A
    simp only [Fintype.card_fin] at hc
    omega
  refine ⟨normalized_counterexample_mem_candidates es rs hrows G hL hdeg hind A parent lam
    (2*k+1) (divisibleUpper k A.card) hparent hleaves hF hf
    (fun s _ => regularEquality_through13 _ hF (by simpa using hf) (by simpa using hf13) _) hfree hlo hhi,?_⟩
  intro q hq
  have hc := basePeelingTests_sound es bs hbase G L S hd hL hS
    (fun x hx => le_of_eq (hdeg x hx).symm) hfree q.1 q.2 (by simpa using hq)
  have hE : 2*m+cutEdges G L S=k*k := counts.1
  have he : cutEdges G L S=k*k-2*m := by omega
  rw [he] at hc
  exact hc

#print axioms normalized_core_upper_through13
#print axioms normalized_candidate_through13

/-- Keep nonstrict density for star cores, and for divisible sizes.
All other equality cases are excluded by the verified Block 1. -/
def screenUpper (k f : Nat) (allowEq : Bool) : Nat :=
  if allowEq then k*(f-2)/2 else divisibleUpper k f

/-- A single finite condition containing every density and degree test.
Unlike residual, it makes NO structural exclusion by diameter or shape. -/
def FullCandidate (k f lam : Nat) (allowEq : Bool) (es : Edges) (m : Nat) : Prop :=
  Candidate k f lam (2*k+1) (screenUpper k f allowEq) es m ∧
  (∀ q ∈ basePeelingTests k es, k*k-2*m+q.1*q.2 ≤ k*(q.1+q.2)) ∧
  (∀ q ∈ oneLeafTests k es, k*k-2*m ≤ leafBound k q.1 q.2.1) ∧
  (∀ q ∈ exceptionalTests k es, k*k-2*m ≤ exceptionalCap k q.1 q.2.1 q.2.2)

instance fullCandidateDecidable (k f lam : Nat) (allowEq : Bool)
    (es : Edges) (m : Nat) : Decidable (FullCandidate k f lam allowEq es m) := by
  unfold FullCandidate
  infer_instance

def fullCandidates (k f lam : Nat) (allowEq : Bool) (es : Edges) : List Nat :=
  (List.range (screenUpper k f allowEq+1)).filter
    (fun m => decide (FullCandidate k f lam allowEq es m))

theorem mem_fullCandidates_iff (k f lam : Nat) (allowEq : Bool)
    (es : Edges) (m : Nat) :
    m ∈ fullCandidates k f lam allowEq es ↔ FullCandidate k f lam allowEq es m := by
  unfold fullCandidates
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    have hm := h.1.2.1
    exact ⟨by omega,h⟩

/-- All four numerical screening families are necessary for an actual
normalized counterexample. No external structural theorem is invoked. -/
theorem normalized_full_candidates {k : Nat} (hk : 2 ≤ k) (h13 : k ≤ 13)
    (es : Edges) (rs bs : List (RelativeRow k))
    (os : List (OneLeafRow k)) (xs : List (ExceptionalRow k))
    (hrows : RelativeRowsOK es rs) (hbase : BasePeelingRowsOK es bs)
    (hone : OneLeafRowsOK es os) (hexc : ExceptionalRowsOK es xs)
    (G : SimpleGraph (Fin (2*k)))
    (hL : (high G k).card = k)
    (hdeg : ∀ x ∈ high G k, (neighbors G x).card = k)
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)
    (hT : (pattern k es).IsTree)
    (A : Finset (Fin k)) (parent : Fin k → Fin k) (lam : Nat)
    (allowEq : Bool)
    (hparent : ∀ x, x ∉ A → parent x ∈ A ∧
      ∀ y, (pattern k es).Adj x y → y=parent x)
    (hleaves : ∀ p ∈ A, (Finset.univ.filter
      (fun x => x ∉ A ∧ parent x=p)).card ≤ lam)
    (hF : ((pattern k es).induce (A : Set (Fin k))).IsTree)
    (hf : 2 ≤ A.card)
    (hstar : allowEq=false →
      ¬ ∃ p, ∀ u v, ((pattern k es).induce (A : Set (Fin k))).Adj u v → u=p ∨ v=p)
    (hfree : ¬ Contains G (pattern k es)) :
    edgeCount (G.induce (high G k : Set (Fin (2*k)))) ∈
      fullCandidates k A.card lam allowEq es := by
  classical
  let L := high G k
  let S := Lᶜ
  let m := edgeCount (G.induce (L : Set (Fin (2*k))))
  have hS : S.card = k := by
    dsimp [S]
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    change L.card = k at hL
    omega
  have hd : Disjoint L S := by
    apply Finset.disjoint_left.mpr
    intro x hx hxS
    exact (Finset.mem_compl.mp hxS) hx
  have hu : L ∪ S = Finset.univ := by
    ext x
    simp [S]
  have hind' : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y :=
    fun x hx y hy => hind x y (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy)
  have counts := normalized_edge_counts G L k hL hdeg hind'
  have hE : 2*m+cutEdges G L S=k*k := counts.1
  have he : cutEdges G L S=k*k-2*m := by omega
  have hm : m+edgeCount G=k*k := by
    have h := counts.2
    change edgeCount G+m=k*k at h
    omega
  have hx : ∃ x, k ≤ (neighbors G x).card := by
    have hp : 0 < L.card := by
      change L.card = k at hL
      omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
    exact ⟨x,le_of_eq (hdeg x hx).symm⟩
  have hcore : LeafCore (pattern k es) A := by
    intro x hx
    exact ⟨parent x,(hparent x hx).1,(hparent x hx).2⟩
  have hlo := lower_m_through13 k m hk h13 G (pattern k es) hT hfree hm hx
  have hhi : m ≤ screenUpper k A.card allowEq := by
    by_cases hallow : allowEq = false
    · simpa [screenUpper,hallow] using
        normalized_core_upper_through13 hk h13 G (pattern k es) A hL hcore hF hf
          (hstar hallow) hfree
    · have hfc : Fintype.card (A : Set (Fin k)) = A.card := by simp
      have hLc : Fintype.card (L : Set (Fin (2*k))) = k := by
        calc
          Fintype.card (L : Set (Fin (2*k))) = L.card := by simp
          _ = k := hL
      have hn : 0 < Fintype.card (L : Set (Fin (2*k))) := by omega
      have hno := high_core_free k k G (pattern k es) A le_rfl hcore hfree
      have hb := tree_free_edge_bound _ hF (by simpa only [hfc] using hf) _ hn hno
      rw [← edgeCount_eq_ncard,hfc,hLc] at hb
      change 2*m ≤ (A.card-2)*k at hb
      have hh : 2*m ≤ k*(A.card-2) := by
        simpa only [Nat.mul_comm (A.card-2) k] using hb
      have htrue : allowEq = true := by
        cases allowEq <;> simp_all
      simp [screenUpper,htrue]
      omega
  have hf13 : A.card ≤ 13 := by
    have hc := Finset.card_le_univ A
    simp only [Fintype.card_fin] at hc
    omega
  have hC := normalized_counterexample_mem_candidates es rs hrows G hL hdeg hind
    A parent lam (2*k+1) (screenUpper k A.card allowEq) hparent hleaves hF hf
    (fun s _ => regularEquality_through13 _ hF (by simpa using hf) (by simpa using hf13) _)
    hfree hlo hhi
  have hdeg' : ∀ x ∈ L, k ≤ (neighbors G x).card :=
    fun x hx => le_of_eq (hdeg x hx).symm
  apply (mem_fullCandidates_iff k A.card lam allowEq es m).mpr
  refine ⟨(mem_candidates_iff _ _ _ _ _ _ _).mp hC,?_,?_,?_⟩
  · intro q hq
    have hh := basePeelingTests_sound es bs hbase G L S hd hL hS
      hdeg' hfree q.1 q.2 hq
    rwa [he] at hh
  · intro q hq
    rcases q with ⟨a,b,s⟩
    have hh := oneLeafTests_sound es os hone G L S hL hS hd hdeg' hfree a b s hq
    rwa [he] at hh
  · intro q hq
    rcases q with ⟨a,b,D⟩
    have hh := exceptionalTests_sound es xs hexc G L S hL hS hd hu hdeg' hfree a b D hq
    rwa [he] at hh

/-- The only structural exclusions that remain after the arithmetic
tests: paths or a single branching vertex with at most two long arms. -/
def pathLike (k : Nat) (es : Edges) : Bool := Id.run do
  let vs := List.range k
  let leaves := vs.filter (fun v => deg es vs v == 1)
  let branch := vs.filter (fun v => decide (2 < deg es vs v))
  if branch.isEmpty then return true
  if branch.length == 1 then
    return decide (leaves.length-2 ≤
      (leaves.filter (fun v => adjacent es v branch.head!)).length)
  return false

def diameterAtMost5 (k : Nat) (es : Edges) : Bool :=
  (List.range k).all (fun v => (reachable es (List.range k) v 5).length == k)

/-- Checked core layout. Every omitted vertex has a parent in the
core; both adjacency directions and connectedness are checked.
Acyclicity will be inherited from the actual target tree. -/
structure CoreRow (k : Nat) where
  order : Array (Fin k)
  edges : Edges
  parents : Array (Fin k)
  lam : Nat
  allowEq : Bool

def CoreRow.f {k : Nat} (r : CoreRow k) (i : Fin r.order.size) : Fin k :=
  r.order[i.val]

def CoreRow.A {k : Nat} (r : CoreRow k) : Finset (Fin k) :=
  Finset.univ.image r.f

def CoreRow.parent {k : Nat} (r : CoreRow k) (x : Fin k) : Fin k :=
  r.parents[x.val]?.getD x

def CoreOK {k : Nat} (es : Edges) (r : CoreRow k) : Prop :=
  2 ≤ r.order.size ∧
  (∀ i j, r.f i=r.f j → i=j) ∧
  (∀ i j, (pattern r.order.size r.edges).Adj i j ↔
    (pattern k es).Adj (r.f i) (r.f j)) ∧
  Erdos580.Equality.EarlierConnected (pattern r.order.size r.edges) ∧
  (∀ x, x ∉ r.A → r.parent x ∈ r.A ∧
    ∀ y, (pattern k es).Adj x y → y=r.parent x) ∧
  (∀ p ∈ r.A, (Finset.univ.filter (fun x => x ∉ r.A ∧ r.parent x=p)).card ≤ r.lam) ∧
  (r.allowEq=false → ∀ p ∈ r.A, ∃ u ∈ r.A, ∃ v ∈ r.A,
    (pattern k es).Adj u v ∧ u≠p ∧ v≠p)

set_option synthInstance.maxSize 4096 in
instance coreOKDecidable {k : Nat} (es : Edges) (r : CoreRow k) :
    Decidable (CoreOK es r) := by
  letI : DecidableRel (pattern k es).Adj := patternDecidable k es
  letI : DecidableRel (pattern r.order.size r.edges).Adj :=
    patternDecidable r.order.size r.edges
  letI : Decidable (Erdos580.Equality.EarlierConnected (pattern r.order.size r.edges)) := by
    unfold Erdos580.Equality.EarlierConnected
    infer_instance
  unfold CoreOK
  infer_instance

/-- The finite layout is a certificate for the exact induced core,
not a substitute for the assumption that the target is a tree. -/
theorem coreOK_sound {k : Nat} (es : Edges) (r : CoreRow k)
    (h : CoreOK es r) (hT : (pattern k es).IsTree) :
    r.A.card=r.order.size ∧
    ((pattern k es).induce (r.A : Set (Fin k))).IsTree ∧
    (∀ x, x ∉ r.A → r.parent x ∈ r.A ∧
      ∀ y, (pattern k es).Adj x y → y=r.parent x) ∧
    (∀ p ∈ r.A, (Finset.univ.filter (fun x => x ∉ r.A ∧ r.parent x=p)).card ≤ r.lam) ∧
    (r.allowEq=false →
      ¬ ∃ p, ∀ u v, ((pattern k es).induce (r.A : Set (Fin k))).Adj u v → u=p ∨ v=p) := by
  classical
  obtain ⟨ha,hi,hrel,hconn,hp,hl,hs⟩ := h
  let Q := pattern r.order.size r.edges
  let T := pattern k es
  let g : Fin r.order.size → ↥r.A := fun i =>
    ⟨r.f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hgi : Function.Injective g := fun i j he => hi i j (congrArg Subtype.val he)
  have hgs : Function.Surjective g := by
    intro x
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp x.property
    exact ⟨i,Subtype.ext he⟩
  let e : Q ≃g T.induce (r.A : Set (Fin k)) :=
    { toEquiv := Equiv.ofBijective g ⟨hgi,hgs⟩
      map_rel_iff' := fun {u v} => (hrel u v).symm }
  let j : Q →g T :=
    { toFun := r.f
      map_rel' := fun {u v} he => (hrel u v).mp he }
  have hji : Function.Injective j := fun u v he => hi u v he
  have hQ : Q.IsTree :=
    ⟨Erdos580.Equality.connected_of_earlier Q (by omega) hconn,
      hT.IsAcyclic.comap j hji⟩
  have hc := Fintype.card_congr e.toEquiv
  have hcardA : Fintype.card (r.A : Set (Fin k)) = r.A.card := by simp
  rw [Fintype.card_fin,hcardA] at hc
  refine ⟨hc.symm,e.isTree_iff.mp hQ,hp,hl,?_⟩
  intro he
  rintro ⟨p,hp'⟩
  obtain ⟨u,hu,v,hv,ha',hup,hvp⟩ := hs he p.val p.property
  rcases hp' ⟨u,hu⟩ ⟨v,hv⟩ ha' with h1 | h2
  · exact hup (congrArg Subtype.val h1)
  · exact hvp (congrArg Subtype.val h2)

/-- Row verification does not discard any small-diameter graph by
assumption. For a nonstar, every possible arithmetic survivor must
be in the original list or be a path-like case retained separately. -/
def FinalRowOK {k : Nat} (es : Edges) : Option (CoreRow k) → Prop
  | none => ∃ p : Fin k, ∀ u v : Fin k, (pattern k es).Adj u v → u=p ∨ v=p
  | some r => CoreOK es r ∧
      (∀ m ∈ fullCandidates k r.order.size r.lam r.allowEq es,
        m ∈ residual 0 k es ∨ pathLike k es = true) ∧
      (diameterAtMost5 k es = true →
        fullCandidates k r.order.size r.lam r.allowEq es = [])

set_option synthInstance.maxSize 4096 in
instance finalRowOKDecidable {k : Nat} (es : Edges) (r : Option (CoreRow k)) :
    Decidable (FinalRowOK es r) := by
  letI : DecidableRel (pattern k es).Adj := patternDecidable k es
  cases r <;> unfold FinalRowOK <;> infer_instance

def finalRowCases {k : Nat} (es : Edges) (r : Option (CoreRow k)) : List Nat :=
  match r with
  | none => []
  | some c => fullCandidates k c.order.size c.lam c.allowEq es

/-- Main per-representative reduction: a counterexample survives the
checked full list; in particular the small-diameter shortcut is no
longer necessary. The other four checked row families are still
explicit inputs, and will be joined to the same representative table. -/
theorem finalRow_sound {k : Nat} (hk : 2 ≤ k) (h13 : k ≤ 13)
    (es : Edges) (r : Option (CoreRow k)) (hr : FinalRowOK es r)
    (rs bs : List (RelativeRow k)) (os : List (OneLeafRow k))
    (xs : List (ExceptionalRow k))
    (hrows : RelativeRowsOK es rs) (hbase : BasePeelingRowsOK es bs)
    (hone : OneLeafRowsOK es os) (hexc : ExceptionalRowsOK es xs)
    (G : SimpleGraph (Fin (2*k)))
    (hL : (high G k).card = k)
    (hdeg : ∀ x ∈ high G k, (neighbors G x).card = k)
    (hind : ∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y)
    (hT : (pattern k es).IsTree) (hfree : ¬ Contains G (pattern k es)) :
    let m := edgeCount (G.induce (high G k : Set (Fin (2*k))))
    m ∈ finalRowCases es r ∧ (m ∈ residual 0 k es ∨ pathLike k es = true) ∧
      diameterAtMost5 k es = false := by
  classical
  cases r with
  | none =>
    exfalso
    obtain ⟨p,hp⟩ := hr
    have hpos : 0 < (high G k).card := by omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
    apply hfree
    cases k with
    | zero => omega
    | succ n =>
      exact Erdos580.Equality.star_contains_of_degree (pattern (n+1) es) p hp G v
        (by have hh := hdeg v hv; omega)
  | some r =>
    obtain ⟨hok,hsubset,hdiam⟩ := hr
    obtain ⟨hc,hF,hp,hl,hs⟩ := coreOK_sound es r hok hT
    have hf : 2 ≤ r.A.card := by
      rw [hc]
      exact hok.1
    have hh := normalized_full_candidates hk h13 es rs bs os xs hrows hbase hone hexc
      G hL hdeg hind hT r.A r.parent r.lam r.allowEq hp hl hF hf hs hfree
    rw [hc] at hh
    refine ⟨hh,hsubset _ hh,?_⟩
    cases hd : diameterAtMost5 k es
    · rfl
    · rw [hdiam hd] at hh
      simp at hh

#print axioms normalized_full_candidates
#print axioms coreOK_sound
#print axioms finalRow_sound

end Erdos580.Screening
