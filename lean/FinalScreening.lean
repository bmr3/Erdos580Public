import JoinedScreening
import Erdos580.LongPathFinish

namespace Erdos580.Screening
open GraphConnection

/-- The structural shortcut has a semantic interpretation in every
normalized host. The two executable shape predicates are definitionally
equal; no structural conclusion is drawn from a bare Boolean flag. -/
def PathExcluded (k : Nat) (es : Edges) : Prop :=
  ∀ G : SimpleGraph (Fin (2*k)),
    (high G k).card = k →
    (∀ x y, x ∉ high G k → y ∉ high G k → ¬ G.Adj x y) →
    pathLike k es = true → Contains G (pattern k es)

theorem path_excluded_batch {k : Nat} (hk : 1 ≤ k)
    (cores : Array (Edges × Option (CoreRow k)))
    (paths : Array (Edges × Option (PathRow k)))
    (ha : Aligned cores paths)
    (hc : ∀ i : Fin paths.size, PathShapeOK paths[i.val].1 paths[i.val].2) :
    ∀ es ∈ batchEdges cores, PathExcluded k es := by
  intro es hes
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hes
  change cores[i.val].1 = es at hi
  subst es
  obtain ⟨r,hr⟩ := aligned_property cores paths ha PathShapeOK hc i
  intro G hL hind hshape
  have hshape' : pathLikeShape k cores[i.val].1 = true := hshape
  exact normalized_pathShape_contains hk _ r hr hshape' G hL hind

theorem path_excluded_append {k : Nat} {a b : List Edges}
    (ha : ∀ es ∈ a, PathExcluded k es)
    (hb : ∀ es ∈ b, PathExcluded k es) :
    ∀ es ∈ a ++ b, PathExcluded k es := by
  intro es hes
  rcases List.mem_append.mp hes with h | h
  · exact ha es h
  · exact hb es h

#print axioms path_excluded_batch
#print axioms path_excluded_append
end Erdos580.Screening
