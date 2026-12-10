import Lean

namespace Erdos580.Target35Kernel

/-- A neighborhood is represented extensionally; no machine-word arithmetic
    or native evaluation is needed in the soundness lemmas. -/
def Mask (α : Type) := α → Prop

def Included {α : Type} (A B : Mask α) : Prop :=
  ∀ x, A x → B x

/-- Each pair of requirements must be justified by an embedding witness
    in the graph layer. This definition only handles the logical layer. -/
def Compatible {α : Type} (rules : List (Mask α × Mask α))
    (N M : Mask α) : Prop :=
  ∀ p ∈ rules, ¬ (Included p.1 N ∧ Included p.2 M)

theorem included_trans {α : Type} {A B C : Mask α}
    (hAB : Included A B) (hBC : Included B C) :
    Included A C := by
  intro x hx
  exact hBC x (hAB x hx)

/-- Compatibility is downward closed in both neighborhoods. -/
theorem compatible_mono {α : Type} {rules : List (Mask α × Mask α)}
    {N₁ N₂ M₁ M₂ : Mask α}
    (hN : Included N₁ N₂) (hM : Included M₁ M₂)
    (h : Compatible rules N₂ M₂) : Compatible rules N₁ M₁ := by
  intro p hp hw
  exact h p hp ⟨included_trans hw.1 hN, included_trans hw.2 hM⟩

/-- Integer degree aggregation, using only induction and checked arithmetic. -/
theorem sum_le_length_mul (xs : List Nat) (D : Nat)
    (h : ∀ x ∈ xs, x ≤ D) : xs.sum ≤ xs.length * D := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha : a ≤ D := h a (by simp)
    have ht : ∀ x ∈ xs, x ≤ D := by
      intro x hx
      exact h x (by simp [hx])
    have hi := ih ht
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The terminal degree inequality for a Hamiltonian profile certificate.
    The graph layer must establish htotal and hbound; no graph fact is assumed
    as an axiom. The additive formulation avoids truncated subtraction. -/
theorem degree_certificate_sound (k m d D : Nat) (xs : List Nat)
    (hlen : xs.length = k - 1)
    (htotal : 2 * m + d + xs.sum = k * k)
    (hbound : ∀ x ∈ xs, x ≤ D)
    (hcert : 2 * m + d + (k - 1) * D < k * k) : False := by
  have hs := sum_le_length_mul xs D hbound
  rw [hlen] at hs
  omega

-- Small smoke test, using only kernel-checked reduction.
example : (2 * 63 + 12 + 16 * 9 : Nat) < 17 * 17 := by decide

#print axioms included_trans
#print axioms compatible_mono
#print axioms sum_le_length_mul
#print axioms degree_certificate_sound


/-- Two independent omitted vertices, represented by the Bool summand.
The other summand includes all placed core vertices and reserved leaves. -/
def stitch {α V : Type} (f : α → V) (s t : V) : Sum Bool α → V
  | .inl false => s
  | .inl true => t
  | .inr a => f a

theorem stitch_injective {α V : Type} (f : α → V) (s t : V)
    (hf : ∀ a b, f a = f b → a = b)
    (hst : s ≠ t) (hs : ∀ a, f a ≠ s) (ht : ∀ a, f a ≠ t) :
    ∀ x y, stitch f s t x = stitch f s t y → x = y := by
  intro x y h
  cases x with
  | inl b =>
    cases y with
    | inl c =>
      cases b <;> cases c
      · rfl
      · exact False.elim (hst h)
      · exact False.elim (hst h.symm)
      · rfl
    | inr a =>
      cases b
      · exact False.elim (hs a h.symm)
      · exact False.elim (ht a h.symm)
  | inr a =>
    cases y with
    | inl b =>
      cases b
      · exact False.elim (hs a h)
      · exact False.elim (ht a h)
    | inr b =>
      have hab := hf a b h
      cases hab
      rfl

/-- Required neighbors include the images of every adjacent placed
vertex (including any leaves already reserved). -/
def required {α V : Type} (T : Sum Bool α → Sum Bool α → Prop)
    (f : α → V) (b : Bool) : Mask V :=
  fun w => ∃ a, T (.inl b) (.inr a) ∧ f a = w

theorem stitch_adj {α V : Type}
    (T : Sum Bool α → Sum Bool α → Prop) (G : V → V → Prop)
    (f : α → V) (s t : V)
    (hT : ∀ x y, T x y → T y x) (hG : ∀ x y, G x y → G y x)
    (hind : ∀ a b : Bool, ¬ T (.inl a) (.inl b))
    (hin : ∀ a b, T (.inr a) (.inr b) → G (f a) (f b))
    (hS : Included (required T f false) (G s))
    (hU : Included (required T f true) (G t)) :
    ∀ x y, T x y → G (stitch f s t x) (stitch f s t y) := by
  intro x y hxy
  cases x with
  | inl b =>
    cases y with
    | inl c => exact False.elim (hind b c hxy)
    | inr a =>
      cases b
      · exact hS (f a) ⟨a, hxy, rfl⟩
      · exact hU (f a) ⟨a, hxy, rfl⟩
  | inr a =>
    cases y with
    | inl b =>
      cases b
      · exact hG _ _ (hS (f a) ⟨a, hT _ _ hxy, rfl⟩)
      · exact hG _ _ (hU (f a) ⟨a, hT _ _ hxy, rfl⟩)
    | inr b => exact hin a b hxy

/-- The graph-level rule: a certified partial embedding produces an
incompatible pair of neighborhood requirements in any host avoiding
the placed pattern. No claim about completing other leaves is implicit. -/
theorem pair_rule_sound {α V : Type}
    (T : Sum Bool α → Sum Bool α → Prop) (G : V → V → Prop)
    (f : α → V) (s t : V)
    (hT : ∀ x y, T x y → T y x) (hG : ∀ x y, G x y → G y x)
    (hind : ∀ a b : Bool, ¬ T (.inl a) (.inl b))
    (hin : ∀ a b, T (.inr a) (.inr b) → G (f a) (f b))
    (hf : ∀ a b, f a = f b → a = b)
    (hst : s ≠ t) (hs : ∀ a, f a ≠ s) (ht : ∀ a, f a ≠ t)
    (hfree : ¬ ∃ g : Sum Bool α → V,
      (∀ x y, g x = g y → x = y) ∧ (∀ x y, T x y → G (g x) (g y))) :
    ¬ (Included (required T f false) (G s) ∧
       Included (required T f true) (G t)) := by
  intro h
  apply hfree
  exact ⟨stitch f s t, stitch_injective f s t hf hst hs ht,
    stitch_adj T G f s t hT hG hind hin h.1 h.2⟩

/-- Any finite list of independently justified rules is compatible
with the neighborhoods of a counterexample. -/
theorem rules_sound {α : Type} (rules : List (Mask α × Mask α))
    (N M : Mask α)
    (h : ∀ p ∈ rules, (Included p.1 N ∧ Included p.2 M) → False) :
    Compatible rules N M := by
  intro p hp
  exact h p hp

/-- Concrete list masks: the external generator is not trusted. -/
def listIncluded (xs ys : List Nat) : Bool :=
  xs.all (fun x => decide (x ∈ ys))

theorem listIncluded_sound (xs ys : List Nat)
    (h : listIncluded xs ys = true) : ∀ x ∈ xs, x ∈ ys := by
  simpa [listIncluded, List.all_eq_true] using h

theorem listIncluded_complete (xs ys : List Nat)
    (h : ∀ x ∈ xs, x ∈ ys) : listIncluded xs ys = true := by
  simpa [listIncluded, List.all_eq_true] using h

theorem mask_positive_test : listIncluded [1, 4, 7] [0, 1, 4, 6, 7] = true := by decide
theorem mask_negative_test : listIncluded [1, 5, 7] [0, 1, 4, 6, 7] = false := by decide

#print axioms stitch_injective
#print axioms stitch_adj
#print axioms pair_rule_sound
#print axioms rules_sound
#print axioms listIncluded_sound
#print axioms listIncluded_complete
#print axioms mask_positive_test
#print axioms mask_negative_test


/-- A finite witness is checked on all placed vertices and both omitted
vertices. Extra elements in a requirement list are harmless: only
containment of every required neighbor is used in the soundness theorem. -/
def checkPlaced {n k : Nat} (T : Sum Bool (Fin n) → Sum Bool (Fin n) → Bool)
    (H : Fin k → Fin k → Bool) (f : Fin n → Fin k) : Bool :=
  (List.finRange n).all fun a =>
    (List.finRange n).all fun b =>
      decide (f a = f b → a = b) &&
      decide (T (.inr a) (.inr b) = true → H (f a) (f b) = true)

def checkRequirements {n k : Nat}
    (T : Sum Bool (Fin n) → Sum Bool (Fin n) → Bool)
    (f : Fin n → Fin k) (b : Bool) (A : List (Fin k)) : Bool :=
  (List.finRange n).all fun a =>
    decide (T (.inl b) (.inr a) = true → f a ∈ A)

def checkOmitted {n : Nat} (T : Sum Bool (Fin n) → Sum Bool (Fin n) → Bool) : Bool :=
  [false, true].all fun a => [false, true].all fun b =>
    decide (T (.inl a) (.inl b) = false)

theorem andTrueParts (a b : Bool) (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

#print axioms andTrueParts

theorem checkPlaced_sound {n k : Nat}
    (T : Sum Bool (Fin n) → Sum Bool (Fin n) → Bool)
    (H : Fin k → Fin k → Bool) (f : Fin n → Fin k)
    (h : checkPlaced T H f = true) :
    (∀ a b, f a = f b → a = b) ∧
    (∀ a b, T (.inr a) (.inr b) = true → H (f a) (f b) = true) := by
  have hh (a b : Fin n) :=
    List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_finRange a))
      b (List.mem_finRange b)
  constructor
  · intro a b he
    exact (of_decide_eq_true (andTrueParts _ _ (hh a b)).1) he
  · intro a b he
    exact (of_decide_eq_true (andTrueParts _ _ (hh a b)).2) he

theorem checkRequirements_sound {n k : Nat}
    (T : Sum Bool (Fin n) → Sum Bool (Fin n) → Bool)
    (f : Fin n → Fin k) (b : Bool) (A : List (Fin k))
    (h : checkRequirements T f b A = true) :
    ∀ a, T (.inl b) (.inr a) = true → f a ∈ A := by
  intro a ha
  exact (of_decide_eq_true (List.all_eq_true.mp h a (List.mem_finRange a))) ha

theorem checkOmitted_sound {n : Nat}
    (T : Sum Bool (Fin n) → Sum Bool (Fin n) → Bool)
    (h : checkOmitted T = true) :
    ∀ a b : Bool, ¬ T (.inl a) (.inl b) = true := by
  intro a b hab
  have ha : a ∈ [false, true] := by cases a <;> decide
  have hb : b ∈ [false, true] := by cases b <;> decide
  have he : T (.inl a) (.inl b) = false :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb)
  rw [he] at hab
  contradiction

/-- Bridge from a finite certificate on cycle labels to an arbitrary
host. The graph hypotheses explicitly identify the placed pattern,
the cycle edges, and freshness of the two exterior images. -/
theorem checked_pair_rule_sound {n k : Nat} {V : Type}
    (T : Sum Bool (Fin n) → Sum Bool (Fin n) → Bool)
    (H : Fin k → Fin k → Bool) (f : Fin n → Fin k)
    (A B : List (Fin k)) (G : V → V → Prop) (lab : Fin k → V) (s t : V)
    (hP : checkPlaced T H f = true)
    (hI : checkOmitted T = true)
    (hA : checkRequirements T f false A = true)
    (hB : checkRequirements T f true B = true)
    (hT : ∀ x y, T x y = true → T y x = true)
    (hG : ∀ x y, G x y → G y x)
    (hL : ∀ a b, lab a = lab b → a = b)
    (hH : ∀ a b, H a b = true → G (lab a) (lab b))
    (hst : s ≠ t) (hs : ∀ a, lab a ≠ s) (ht : ∀ a, lab a ≠ t)
    (hfree : ¬ ∃ g : Sum Bool (Fin n) → V,
      (∀ x y, g x = g y → x = y) ∧
      (∀ x y, T x y = true → G (g x) (g y))) :
    ¬ ((∀ a ∈ A, G s (lab a)) ∧ (∀ b ∈ B, G t (lab b))) := by
  intro h
  have hp := checkPlaced_sound T H f hP
  apply pair_rule_sound (fun x y => T x y = true) G (fun a => lab (f a)) s t
    hT hG (checkOmitted_sound T hI)
    (fun a b e => hH _ _ (hp.2 a b e))
    (fun a b e => hp.1 a b (hL _ _ e)) hst
    (fun a => hs (f a)) (fun a => ht (f a)) hfree
  constructor
  · intro w hw
    obtain ⟨a, ha, he⟩ := hw
    rw [← he]
    exact h.1 _ (checkRequirements_sound T f false A hA a ha)
  · intro w hw
    obtain ⟨a, ha, he⟩ := hw
    rw [← he]
    exact h.2 _ (checkRequirements_sound T f true B hB a ha)

/-- A real archived witness for tree 13970. The omitted original
vertices are 2 and 15; the placed pattern includes reserved leaf 16.
The other four original leaves are not yet part of this pattern. -/
def real13970Vertex : Sum Bool (Fin 11) → Nat
  | .inl false => 2
  | .inl true => 15
  | .inr a => ([0,1,3,4,6,8,10,11,12,13,16] : List Nat)[a.val]!

def real13970Edges : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(2,6),(6,7),(2,8),
   (8,9),(0,10),(10,11),(11,12),(12,13),(13,14),(10,15),(15,16)]

def real13970T (a b : Sum Bool (Fin 11)) : Bool :=
  decide ((real13970Vertex a, real13970Vertex b) ∈ real13970Edges ∨
          (real13970Vertex b, real13970Vertex a) ∈ real13970Edges)

def cycle17 (a b : Fin 17) : Bool :=
  decide ((a.val + 1) % 17 = b.val ∨ (b.val + 1) % 17 = a.val)

def real13970Map (a : Fin 11) : Fin 17 :=
  ([16,0,4,5,1,2,15,14,13,12,3] : List (Fin 17))[a.val]!

theorem real13970_placed : checkPlaced real13970T cycle17 real13970Map = true := by
  decide +kernel

theorem real13970_omitted : checkOmitted real13970T = true := by
  decide +kernel

theorem real13970_reqA :
    checkRequirements real13970T real13970Map false [0,4,1,2] = true := by
  decide +kernel

theorem real13970_reqB :
    checkRequirements real13970T real13970Map true [15,3] = true := by
  decide +kernel

theorem real13970_reject_missing_leaf :
    checkRequirements real13970T real13970Map true [15] = false := by
  decide +kernel

theorem real13970_reject_collision :
    checkPlaced real13970T cycle17 (fun _ => 0) = false := by
  decide +kernel

#print axioms checkPlaced_sound
#print axioms checkRequirements_sound
#print axioms checkOmitted_sound
#print axioms checked_pair_rule_sound
#print axioms real13970_placed
#print axioms real13970_omitted
#print axioms real13970_reqA
#print axioms real13970_reqB
#print axioms real13970_reject_missing_leaf
#print axioms real13970_reject_collision



/-- Split a list at a chosen occurrence, without a decidable equality
instance and without depending on later library cardinality lemmas. -/
theorem split_at_member {V : Type} (a : V) (ys : List V) (h : a ∈ ys) :
    ∃ l r : List V, ys = l ++ a :: r := by
  induction ys with
  | nil => simp at h
  | cons b ys ih =>
    rcases List.mem_cons.mp h with he | he
    · subst b
      exact ⟨[], ys, rfl⟩
    · obtain ⟨l, r, hr⟩ := ih he
      exact ⟨b :: l, r, by simp [hr]⟩

/-- A distinct list included in another list cannot be longer.
The proof removes one matching occurrence at each induction step. -/
theorem distinct_subset_length {V : Type} (xs ys : List V)
    (hn : xs.Nodup) (hsub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have hn' : a ∉ xs ∧ xs.Nodup := by simpa using hn
    have ha : a ∈ ys := hsub (by simp)
    obtain ⟨l, r, hy⟩ := split_at_member a ys ha
    have ht : xs ⊆ l ++ r := by
      intro v hv
      have hv' : v ∈ ys := hsub (List.mem_cons.mpr (Or.inr hv))
      have hne : v ≠ a := fun he => hn'.1 (he ▸ hv)
      rw [hy] at hv'
      simpa [hne] using hv'
    have hh := ih (l ++ r) hn'.2 ht
    rw [hy]
    simp only [List.length_cons, List.length_append] at hh ⊢
    omega

#print axioms split_at_member
#print axioms distinct_subset_length

/-- A vertex with at least k distinct neighbors has a fresh neighbor
whenever fewer than k vertices have already been used. -/
theorem fresh_neighbor {V : Type} (N used : List V) (k : Nat)
    (hn : N.Nodup) (hd : k ≤ N.length) (hu : used.length < k) :
    ∃ v, v ∈ N ∧ v ∉ used := by
  classical
  by_cases h : ∃ v, v ∈ N ∧ v ∉ used
  · exact h
  · have hsub : N ⊆ used := by
      intro v hv
      by_cases hmem : v ∈ used
      · exact hmem
      · exact False.elim (h ⟨v, hv, hmem⟩)
    have hlen := distinct_subset_length N used hn hsub
    omega

/-- An ordered sequence of leaf assignments. Each chosen vertex
belongs to its parent's neighborhood and differs from all vertices
already used, including all previous choices. -/
inductive FreshChoices {V : Type} : List V → List (List V) → List V → Prop
  | nil (used : List V) : FreshChoices used [] []
  | cons {used N : List V} {Ns : List (List V)} {v : V} {vs : List V}
      (hN : v ∈ N) (hfresh : v ∉ used)
      (hrest : FreshChoices (v :: used) Ns vs) :
      FreshChoices used (N :: Ns) (v :: vs)

theorem greedy_leaf_choices {V : Type} (k : Nat) (used : List V)
    (Ns : List (List V))
    (hsize : used.length + Ns.length ≤ k)
    (hdeg : ∀ N ∈ Ns, N.Nodup ∧ k ≤ N.length) :
    ∃ vs, FreshChoices used Ns vs := by
  induction Ns generalizing used with
  | nil => exact ⟨[], FreshChoices.nil used⟩
  | cons N Ns ih =>
    have hN := hdeg N (by simp)
    have hu : used.length < k := by
      simp only [List.length_cons] at hsize
      omega
    obtain ⟨v, hv, hf⟩ := fresh_neighbor N used k hN.1 hN.2 hu
    have ht : (v :: used).length + Ns.length ≤ k := by
      simp only [List.length_cons] at hsize ⊢
      omega
    have hrest : ∀ M ∈ Ns, M.Nodup ∧ k ≤ M.length := by
      intro M hM
      exact hdeg M (by simp [hM])
    obtain ⟨vs, hvs⟩ := ih (v :: used) ht hrest
    exact ⟨v :: vs, FreshChoices.cons hv hf hvs⟩

#print axioms fresh_neighbor
#print axioms greedy_leaf_choices


/-- Choose distinct fresh vertices for a finite indexed family of
neighborhoods. This is the function-valued version of greedy leaf choice. -/
theorem fresh_fin_assignment {V : Type} (r k : Nat) (used : List V)
    (N : Fin r → List V)
    (hsize : used.length + r ≤ k)
    (hdeg : ∀ i, (N i).Nodup ∧ k ≤ (N i).length) :
    ∃ g : Fin r → V, (∀ i, g i ∈ N i) ∧
      (∀ i, g i ∉ used) ∧ (∀ i j, g i = g j → i = j) := by
  induction r generalizing used with
  | zero =>
    refine ⟨Fin.elim0, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ r ih =>
    have h0 := hdeg 0
    obtain ⟨v, hv, hf⟩ := fresh_neighbor (N 0) used k h0.1 h0.2 (by omega)
    have hh : (v :: used).length + r ≤ k := by
      simp only [List.length_cons]
      omega
    obtain ⟨g, hg, hfr, hinj⟩ :=
      ih (v :: used) (fun i => N i.succ) hh (fun i => hdeg i.succ)
    let F : Fin (r+1) → V := Fin.cases v g
    refine ⟨F, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [F] using hv
      · simpa [F] using hg j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [F] using hf
      · have hj := hfr j
        simp only [List.mem_cons, not_or] at hj
        simpa [F] using hj.2
    · intro i
      refine Fin.cases ?_ (fun a => ?_) i
      · intro j
        refine Fin.cases ?_ (fun b => ?_) j
        · intro _; rfl
        · intro he
          have hb := hfr b
          apply False.elim
          apply hb
          apply List.mem_cons.mpr
          left
          simpa [F] using he.symm
      · intro j
        refine Fin.cases ?_ (fun b => ?_) j
        · intro he
          have ha := hfr a
          apply False.elim
          apply ha
          apply List.mem_cons.mpr
          left
          simpa [F] using he
        · intro he
          have hab : a = b := hinj a b (by simpa [F] using he)
          rw [hab]

/-- Extend an embedding of a marked pattern by all its remaining leaves.
The explicit parent condition prevents extending a leaf at a low-degree
vertex unless a sufficiently large neighbor list is actually available. -/
theorem extend_leaf_embedding {α V : Type} {r k : Nat}
    (T : Sum (Fin r) α → Sum (Fin r) α → Prop)
    (G : V → V → Prop) (f : α → V) (parent : Fin r → α)
    (placed : List α) (N : Fin r → List V)
    (hcover : ∀ a, a ∈ placed) (hsize : placed.length + r ≤ k)
    (hf : ∀ a b, f a = f b → a = b)
    (hin : ∀ a b, T (.inr a) (.inr b) → G (f a) (f b))
    (hT : ∀ a b, T a b → T b a) (hG : ∀ a b, G a b → G b a)
    (hparent : ∀ i a, T (.inl i) (.inr a) → a = parent i)
    (hno : ∀ i j, ¬ T (.inl i) (.inl j))
    (hdeg : ∀ i, (N i).Nodup ∧ k ≤ (N i).length)
    (hN : ∀ i v, v ∈ N i → G (f (parent i)) v) :
    ∃ g : Sum (Fin r) α → V,
      (∀ x y, g x = g y → x = y) ∧ (∀ x y, T x y → G (g x) (g y)) := by
  let used := placed.map f
  have hu : used.length + r ≤ k := by simpa [used] using hsize
  obtain ⟨g, hg, hfr, hi⟩ := fresh_fin_assignment r k used N hu hdeg
  have hmem (a : α) : f a ∈ used := by
    exact List.mem_map.mpr ⟨a, hcover a, rfl⟩
  refine ⟨Sum.elim g f, ?_, ?_⟩
  · intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (hi i j h)
      | inr a =>
        change g i = f a at h
        exact False.elim (hfr i (by rw [h]; exact hmem a))
    | inr a =>
      cases y with
      | inl i =>
        change f a = g i at h
        exact False.elim (hfr i (by rw [← h]; exact hmem a))
      | inr b => exact congrArg Sum.inr (hf a b h)
  · intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact False.elim (hno i j h)
      | inr a =>
        have he := hparent i a h
        subst a
        exact hG _ _ (hN i _ (hg i))
    | inr a =>
      cases y with
      | inl i =>
        have he := hparent i a (hT _ _ h)
        subst a
        exact hN i _ (hg i)
      | inr b => exact hin a b h

#print axioms fresh_fin_assignment
#print axioms extend_leaf_embedding


/-- Exact original vertex labels, including the four leaves not
present in the marked-core witness. -/
abbrev Real13970Placed := Sum Bool (Fin 11)
abbrev Real13970Full := Sum (Fin 4) Real13970Placed

def real13970ParentIndex (i : Fin 4) : Fin 11 :=
  ([3,4,5,9] : List (Fin 11))[i.val]!

def real13970Parent (i : Fin 4) : Real13970Placed :=
  .inr (real13970ParentIndex i)

def real13970PlacedList : List Real13970Placed :=
  [.inl false, .inl true] ++ (List.finRange 11).map Sum.inr

def real13970FullVertex : Real13970Full → Nat
  | .inl i => ([5,7,9,14] : List Nat)[i.val]!
  | .inr a => real13970Vertex a

def real13970FullT (a b : Real13970Full) : Bool :=
  decide ((real13970FullVertex a, real13970FullVertex b) ∈ real13970Edges ∨
          (real13970FullVertex b, real13970FullVertex a) ∈ real13970Edges)

def real13970Decode (i : Fin 17) : Real13970Full :=
  letI : Inhabited Real13970Full := ⟨.inl 0⟩
  ([.inr (.inr 0), .inr (.inr 1), .inr (.inl false), .inr (.inr 2),
    .inr (.inr 3), .inl 0, .inr (.inr 4), .inl 1,
    .inr (.inr 5), .inl 2, .inr (.inr 6), .inr (.inr 7),
    .inr (.inr 8), .inr (.inr 9), .inl 3, .inr (.inl true),
    .inr (.inr 10)] : List Real13970Full)[i.val]!

theorem real13970_placed_cover (a : Real13970Placed) : a ∈ real13970PlacedList := by
  cases a with
  | inl b => cases b <;> simp [real13970PlacedList]
  | inr a => exact List.mem_append.mpr (Or.inr
      (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩))

theorem real13970_parent_structure :
    ∀ i a, real13970FullT (.inl i) (.inr a) = true → a = real13970Parent i := by
  have h : (List.finRange 4).all (fun i => real13970PlacedList.all
      (fun a => decide (real13970FullT (.inl i) (.inr a) = true →
        a = real13970Parent i))) = true := by decide +kernel
  intro i a he
  exact (of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange i)) a
    (real13970_placed_cover a))) he

theorem real13970_leaves_independent :
    ∀ i j : Fin 4, ¬ real13970FullT (.inl i) (.inl j) = true := by
  have h : (List.finRange 4).all (fun i => (List.finRange 4).all
      (fun j => decide (real13970FullT (.inl i) (.inl j) = false))) = true := by
    decide +kernel
  intro i j he
  have hf := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))
  rw [hf] at he
  contradiction

theorem real13970_decode_labels (i : Fin 17) :
    real13970FullVertex (real13970Decode i) = i.val := by
  have h : (List.finRange 17).all (fun j =>
    decide (real13970FullVertex (real13970Decode j) = j.val)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

/-- One archived marked-core witness now implies an embedding of
the original 17-vertex tree, with all sixteen original edges.
The host hypotheses are explicit and will later be supplied by the
normalized graph layer. No absence-of-the-core premise is assumed. -/
theorem real13970_full_embedding {V : Type}
    (G : V → V → Prop) (lab : Fin 17 → V) (s t : V)
    (N : Fin 4 → List V)
    (hG : ∀ x y, G x y → G y x)
    (hL : ∀ a b, lab a = lab b → a = b)
    (hC : ∀ a b, cycle17 a b = true → G (lab a) (lab b))
    (hst : s ≠ t) (hs : ∀ a, lab a ≠ s) (ht : ∀ a, lab a ≠ t)
    (hA : ∀ a ∈ ([0,4,1,2] : List (Fin 17)), G s (lab a))
    (hB : ∀ a ∈ ([15,3] : List (Fin 17)), G t (lab a))
    (hdeg : ∀ i, (N i).Nodup ∧ 17 ≤ (N i).length)
    (hN : ∀ i v, v ∈ N i → G (lab (real13970Map (real13970ParentIndex i))) v) :
    ∃ g : Fin 17 → V, (∀ a b, g a = g b → a = b) ∧
      (∀ a b, ((a.val,b.val) ∈ real13970Edges ∨
        (b.val,a.val) ∈ real13970Edges) → G (g a) (g b)) := by
  let f := fun a => lab (real13970Map a)
  let p := stitch f s t
  have hp := checkPlaced_sound real13970T cycle17 real13970Map real13970_placed
  have hpi := stitch_injective f s t
    (fun a b he => hp.1 a b (hL _ _ he)) hst
    (fun a => hs _) (fun a => ht _)
  have hsym : ∀ a b, real13970T a b = true → real13970T b a = true := by
    intro a b he
    unfold real13970T at *
    exact decide_eq_true ((of_decide_eq_true he).elim Or.inr Or.inl)
  have hreqA : Included (required (fun a b => real13970T a b = true) f false) (G s) := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact hA _ (checkRequirements_sound _ _ _ _ real13970_reqA a ha)
  have hreqB : Included (required (fun a b => real13970T a b = true) f true) (G t) := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact hB _ (checkRequirements_sound _ _ _ _ real13970_reqB a ha)
  have hpa := stitch_adj (fun a b => real13970T a b = true) G f s t
    hsym hG (checkOmitted_sound _ real13970_omitted)
    (fun a b he => hC _ _ (hp.2 a b he)) hreqA hreqB
  have hsymFull : ∀ a b, real13970FullT a b = true → real13970FullT b a = true := by
    intro a b he
    unfold real13970FullT at *
    exact decide_eq_true ((of_decide_eq_true he).elim Or.inr Or.inl)
  have hsize : real13970PlacedList.length + 4 ≤ 17 := by decide +kernel
  obtain ⟨q, hqi, hqa⟩ := extend_leaf_embedding
    (fun a b => real13970FullT a b = true) G p real13970Parent
    real13970PlacedList N real13970_placed_cover hsize hpi hpa
    hsymFull hG real13970_parent_structure real13970_leaves_independent hdeg hN
  refine ⟨fun a => q (real13970Decode a), ?_, ?_⟩
  · intro a b he
    have he' := congrArg real13970FullVertex (hqi _ _ he)
    rw [real13970_decode_labels, real13970_decode_labels] at he'
    exact Fin.ext he'
  · intro a b he
    apply hqa
    unfold real13970FullT
    apply decide_eq_true
    rw [real13970_decode_labels, real13970_decode_labels]
    exact he

#print axioms real13970_placed_cover
#print axioms real13970_parent_structure
#print axioms real13970_leaves_independent
#print axioms real13970_decode_labels
#print axioms real13970_full_embedding


/-- Finite enumeration of the placed vertices, including the two exterior images. -/
def placedVertices (n : Nat) : List (Sum Bool (Fin n)) :=
  [.inl false, .inl true] ++ (List.finRange n).map Sum.inr

theorem placedVertices_cover {n : Nat} (a : Sum Bool (Fin n)) :
    a ∈ placedVertices n := by
  cases a with
  | inl b => cases b <;> simp [placedVertices]
  | inr a => exact List.mem_append.mpr (Or.inr
      (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩))

/-- Full-layout checks: each remaining leaf attaches only to its certified
high-vertex parent, and no two remaining leaves are adjacent. -/
def checkLeafParents {r n : Nat}
    (T : Sum (Fin r) (Sum Bool (Fin n)) → Sum (Fin r) (Sum Bool (Fin n)) → Bool)
    (parent : Fin r → Fin n) : Bool :=
  (List.finRange r).all fun i => (placedVertices n).all fun a =>
    decide (T (.inl i) (.inr a) = true → a = Sum.inr (parent i))

def checkLeafIndependent {r n : Nat}
    (T : Sum (Fin r) (Sum Bool (Fin n)) → Sum (Fin r) (Sum Bool (Fin n)) → Bool) : Bool :=
  (List.finRange r).all fun i => (List.finRange r).all fun j =>
    decide (T (.inl i) (.inl j) = false)

theorem checkLeafParents_sound {r n : Nat}
    (T : Sum (Fin r) (Sum Bool (Fin n)) → Sum (Fin r) (Sum Bool (Fin n)) → Bool)
    (parent : Fin r → Fin n) (h : checkLeafParents T parent = true) :
    ∀ i a, T (.inl i) (.inr a) = true → a = Sum.inr (parent i) := by
  intro i a he
  exact (of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange i)) a
    (placedVertices_cover a))) he

theorem checkLeafIndependent_sound {r n : Nat}
    (T : Sum (Fin r) (Sum Bool (Fin n)) → Sum (Fin r) (Sum Bool (Fin n)) → Bool)
    (h : checkLeafIndependent T = true) :
    ∀ i j, ¬ T (.inl i) (.inl j) = true := by
  intro i j he
  have hf : T (.inl i) (.inl j) = false :=
    of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))
  rw [hf] at he
  contradiction

def coreOf {r n : Nat}
    (T : Sum (Fin r) (Sum Bool (Fin n)) → Sum (Fin r) (Sum Bool (Fin n)) → Bool)
    (a b : Sum Bool (Fin n)) : Bool := T (.inr a) (.inr b)

/-- A single soundness theorem for arbitrary marked-core data, not just
the first archived map. The core is a restriction of the full target,
so the certificate cannot silently discard an edge of the placed pattern. -/
theorem checked_full_embedding {r n c k : Nat} {V : Type}
    (T : Sum (Fin r) (Sum Bool (Fin n)) → Sum (Fin r) (Sum Bool (Fin n)) → Bool)
    (H : Fin c → Fin c → Bool) (f : Fin n → Fin c)
    (parent : Fin r → Fin n) (A B : List (Fin c))
    (G : V → V → Prop) (lab : Fin c → V) (s t : V)
    (N : Fin r → List V)
    (hP : checkPlaced (coreOf T) H f = true)
    (hI : checkOmitted (coreOf T) = true)
    (hA : checkRequirements (coreOf T) f false A = true)
    (hB : checkRequirements (coreOf T) f true B = true)
    (hparent : checkLeafParents T parent = true)
    (hno : checkLeafIndependent T = true)
    (hsize : (placedVertices n).length + r ≤ k)
    (hT : ∀ x y, T x y = true → T y x = true)
    (hG : ∀ x y, G x y → G y x)
    (hL : ∀ a b, lab a = lab b → a = b)
    (hH : ∀ a b, H a b = true → G (lab a) (lab b))
    (hst : s ≠ t) (hs : ∀ a, lab a ≠ s) (ht : ∀ a, lab a ≠ t)
    (hS : ∀ a ∈ A, G s (lab a)) (hU : ∀ a ∈ B, G t (lab a))
    (hdeg : ∀ i, (N i).Nodup ∧ k ≤ (N i).length)
    (hN : ∀ i v, v ∈ N i → G (lab (f (parent i))) v) :
    ∃ g : Sum (Fin r) (Sum Bool (Fin n)) → V,
      (∀ x y, g x = g y → x = y) ∧
      (∀ x y, T x y = true → G (g x) (g y)) := by
  let p := fun a => lab (f a)
  have hp := checkPlaced_sound (coreOf T) H f hP
  have hpi := stitch_injective p s t
    (fun a b he => hp.1 a b (hL _ _ he)) hst
    (fun a => hs (f a)) (fun a => ht (f a))
  have hsym : ∀ a b, coreOf T a b = true → coreOf T b a = true := by
    intro a b he
    exact hT _ _ he
  have hreqA : Included (required (fun a b => coreOf T a b = true) p false) (G s) := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact hS _ (checkRequirements_sound _ _ _ _ hA a ha)
  have hreqB : Included (required (fun a b => coreOf T a b = true) p true) (G t) := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact hU _ (checkRequirements_sound _ _ _ _ hB a ha)
  have hpa := stitch_adj (fun a b => coreOf T a b = true) G p s t
    hsym hG (checkOmitted_sound _ hI)
    (fun a b he => hH _ _ (hp.2 a b he)) hreqA hreqB
  exact extend_leaf_embedding
    (fun a b => T a b = true) G (stitch p s t) (fun i => Sum.inr (parent i))
    (placedVertices n) N placedVertices_cover hsize hpi hpa hT hG
    (checkLeafParents_sound T parent hparent) (checkLeafIndependent_sound T hno)
    hdeg hN

/-- Transfer the full-layout embedding to the original target labels.
No assertion that a partial pattern is absent is required. -/
theorem transport_full_embedding {r n : Nat} {W V : Type}
    (T : Sum (Fin r) (Sum Bool (Fin n)) → Sum (Fin r) (Sum Bool (Fin n)) → Bool)
    (E : W → W → Prop) (G : V → V → Prop)
    (decode : W → Sum (Fin r) (Sum Bool (Fin n)))
    (hi : ∀ a b, decode a = decode b → a = b)
    (he : ∀ a b, E a b → T (decode a) (decode b) = true)
    (h : ∃ g : Sum (Fin r) (Sum Bool (Fin n)) → V,
      (∀ x y, g x = g y → x = y) ∧
      (∀ x y, T x y = true → G (g x) (g y))) :
    ∃ g : W → V, (∀ a b, g a = g b → a = b) ∧
      (∀ a b, E a b → G (g a) (g b)) := by
  obtain ⟨g, hgi, hge⟩ := h
  exact ⟨fun a => g (decode a), fun a b e => hi a b (hgi _ _ e),
    fun a b e => hge _ _ (he a b e)⟩

/-- Regression: the archived full tree passes the generic layout checker. -/
theorem real13970_generic_layout :
    checkLeafParents real13970FullT real13970ParentIndex = true ∧
    checkLeafIndependent real13970FullT = true ∧
    checkPlaced (coreOf real13970FullT) cycle17 real13970Map = true ∧
    checkOmitted (coreOf real13970FullT) = true ∧
    checkRequirements (coreOf real13970FullT) real13970Map false [0,4,1,2] = true ∧
    checkRequirements (coreOf real13970FullT) real13970Map true [15,3] = true := by
  decide +kernel

theorem real13970_reject_wrong_parent :
    checkLeafParents real13970FullT (fun _ => (0 : Fin 11)) = false := by
  decide +kernel

#print axioms placedVertices_cover
#print axioms checkLeafParents_sound
#print axioms checkLeafIndependent_sound
#print axioms checked_full_embedding
#print axioms transport_full_embedding
#print axioms real13970_generic_layout
#print axioms real13970_reject_wrong_parent


/-- Check the original target's labels and edges, rather than trusting
a proposed relabeling or a generator's assertion of isomorphism. -/
def checkDecode {r n k : Nat}
    (E : Fin k → Fin k → Bool)
    (T : Sum (Fin r) (Sum Bool (Fin n)) → Sum (Fin r) (Sum Bool (Fin n)) → Bool)
    (decode : Fin k → Sum (Fin r) (Sum Bool (Fin n))) : Bool :=
  (List.finRange k).all fun a => (List.finRange k).all fun b =>
    decide (decode a = decode b → a = b) &&
    decide (E a b = true → T (decode a) (decode b) = true)

theorem checkDecode_sound {r n k : Nat}
    (E : Fin k → Fin k → Bool)
    (T : Sum (Fin r) (Sum Bool (Fin n)) → Sum (Fin r) (Sum Bool (Fin n)) → Bool)
    (decode : Fin k → Sum (Fin r) (Sum Bool (Fin n)))
    (h : checkDecode E T decode = true) :
    (∀ a b, decode a = decode b → a = b) ∧
    (∀ a b, E a b = true → T (decode a) (decode b) = true) := by
  have hh (a b : Fin k) :=
    List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_finRange a))
      b (List.mem_finRange b)
  constructor
  · intro a b he
    exact (of_decide_eq_true (andTrueParts _ _ (hh a b)).1) he
  · intro a b he
    exact (of_decide_eq_true (andTrueParts _ _ (hh a b)).2) he

/-- Sound forbidden mask pair for an original tree-free host.
All layout and relabeling conditions are finite checks; adjacency,
distinctness, and neighbor-list hypotheses remain graph obligations. -/
theorem checked_full_pair_rule_sound {r n c k : Nat} {V : Type}
    (E : Fin k → Fin k → Bool)
    (T : Sum (Fin r) (Sum Bool (Fin n)) → Sum (Fin r) (Sum Bool (Fin n)) → Bool)
    (decode : Fin k → Sum (Fin r) (Sum Bool (Fin n)))
    (H : Fin c → Fin c → Bool) (f : Fin n → Fin c)
    (parent : Fin r → Fin n) (A B : List (Fin c))
    (G : V → V → Prop) (lab : Fin c → V) (s t : V)
    (N : Fin r → List V)
    (hD : checkDecode E T decode = true)
    (hP : checkPlaced (coreOf T) H f = true)
    (hI : checkOmitted (coreOf T) = true)
    (hA : checkRequirements (coreOf T) f false A = true)
    (hB : checkRequirements (coreOf T) f true B = true)
    (hparent : checkLeafParents T parent = true)
    (hno : checkLeafIndependent T = true)
    (hsize : (placedVertices n).length + r ≤ k)
    (hT : ∀ x y, T x y = true → T y x = true)
    (hG : ∀ x y, G x y → G y x)
    (hL : ∀ a b, lab a = lab b → a = b)
    (hH : ∀ a b, H a b = true → G (lab a) (lab b))
    (hst : s ≠ t) (hs : ∀ a, lab a ≠ s) (ht : ∀ a, lab a ≠ t)
    (hdeg : ∀ i, (N i).Nodup ∧ k ≤ (N i).length)
    (hN : ∀ i v, v ∈ N i → G (lab (f (parent i))) v)
    (hfree : ¬ ∃ g : Fin k → V, (∀ a b, g a = g b → a = b) ∧
      (∀ a b, E a b = true → G (g a) (g b))) :
    ¬ ((∀ a ∈ A, G s (lab a)) ∧ (∀ b ∈ B, G t (lab b))) := by
  intro h
  have hdec := checkDecode_sound E T decode hD
  apply hfree
  exact transport_full_embedding T (fun a b => E a b = true) G decode
    hdec.1 hdec.2
    (checked_full_embedding T H f parent A B G lab s t N
      hP hI hA hB hparent hno hsize hT hG hL hH hst hs ht
      h.1 h.2 hdeg hN)

def real13970Original (a b : Fin 17) : Bool :=
  decide ((a.val, b.val) ∈ real13970Edges ∨ (b.val, a.val) ∈ real13970Edges)

theorem real13970_checked_decode :
    checkDecode real13970Original real13970FullT real13970Decode = true := by
  decide +kernel

theorem real13970_reject_constant_decode :
    checkDecode real13970Original real13970FullT
      (fun _ => real13970Decode 0) = false := by
  decide +kernel

/-- The actual archived mask rule now follows from the generic checker,
with absence of the original 17-vertex tree as its only avoidance premise. -/
theorem real13970_generic_forbidden {V : Type}
    (G : V → V → Prop) (lab : Fin 17 → V) (s t : V)
    (N : Fin 4 → List V)
    (hG : ∀ x y, G x y → G y x)
    (hL : ∀ a b, lab a = lab b → a = b)
    (hC : ∀ a b, cycle17 a b = true → G (lab a) (lab b))
    (hst : s ≠ t) (hs : ∀ a, lab a ≠ s) (ht : ∀ a, lab a ≠ t)
    (hdeg : ∀ i, (N i).Nodup ∧ 17 ≤ (N i).length)
    (hN : ∀ i v, v ∈ N i → G (lab (real13970Map (real13970ParentIndex i))) v)
    (hfree : ¬ ∃ g : Fin 17 → V, (∀ a b, g a = g b → a = b) ∧
      (∀ a b, real13970Original a b = true → G (g a) (g b))) :
    ¬ ((∀ a ∈ ([0,4,1,2] : List (Fin 17)), G s (lab a)) ∧
       (∀ b ∈ ([15,3] : List (Fin 17)), G t (lab b))) := by
  have hsym : ∀ a b, real13970FullT a b = true → real13970FullT b a = true := by
    intro a b he
    unfold real13970FullT at *
    exact decide_eq_true ((of_decide_eq_true he).elim Or.inr Or.inl)
  have hsize : (placedVertices 11).length + 4 ≤ 17 := by decide +kernel
  exact checked_full_pair_rule_sound real13970Original real13970FullT real13970Decode
    cycle17 real13970Map real13970ParentIndex [0,4,1,2] [15,3] G lab s t N
    real13970_checked_decode
    real13970_generic_layout.2.2.1
    real13970_generic_layout.2.2.2.1
    real13970_generic_layout.2.2.2.2.1
    real13970_generic_layout.2.2.2.2.2
    real13970_generic_layout.1 real13970_generic_layout.2.1
    hsize hsym hG hL hC hst hs ht hdeg hN hfree

#print axioms checkDecode_sound
#print axioms checked_full_pair_rule_sound
#print axioms real13970_checked_decode
#print axioms real13970_reject_constant_decode
#print axioms real13970_generic_forbidden


/-- A finite certificate for an injective edge-preserving relabeling. -/
def checkCycleMap {c : Nat} (H : Fin c → Fin c → Bool)
    (p : Fin c → Fin c) : Bool :=
  (List.finRange c).all fun a => (List.finRange c).all fun b =>
    decide (p a = p b → a = b) &&
    decide (H a b = true → H (p a) (p b) = true)

theorem checkCycleMap_sound {c : Nat} (H : Fin c → Fin c → Bool)
    (p : Fin c → Fin c) (h : checkCycleMap H p = true) :
    (∀ a b, p a = p b → a = b) ∧
    (∀ a b, H a b = true → H (p a) (p b) = true) := by
  have hh (a b : Fin c) :=
    List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_finRange a))
      b (List.mem_finRange b)
  constructor
  · intro a b he
    exact (of_decide_eq_true (andTrueParts _ _ (hh a b)).1) he
  · intro a b he
    exact (of_decide_eq_true (andTrueParts _ _ (hh a b)).2) he

def rotate17 (s a : Fin 17) : Fin 17 :=
  ⟨(a.val + s.val) % 17, Nat.mod_lt _ (by decide)⟩

def reflect17 (a : Fin 17) : Fin 17 :=
  ⟨16 - a.val, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem rotate17_checked (s : Fin 17) :
    checkCycleMap cycle17 (rotate17 s) = true := by
  have h : (List.finRange 17).all
      (fun j => checkCycleMap cycle17 (rotate17 j)) = true := by
    decide +kernel
  exact List.all_eq_true.mp h s (List.mem_finRange s)

theorem reflect17_checked : checkCycleMap cycle17 reflect17 = true := by
  decide +kernel

theorem checkedCycleMap_comp {c : Nat} (H : Fin c → Fin c → Bool)
    (p q : Fin c → Fin c) (hp : checkCycleMap H p = true)
    (hq : checkCycleMap H q = true) :
    checkCycleMap H (fun a => p (q a)) = true := by
  have hp' := checkCycleMap_sound H p hp
  have hq' := checkCycleMap_sound H q hq
  apply List.all_eq_true.mpr
  intro a _
  apply List.all_eq_true.mpr
  intro b _
  have hi : p (q a) = p (q b) → a = b :=
    fun he => hq'.1 a b (hp'.1 _ _ he)
  have he : H a b = true → H (p (q a)) (p (q b)) = true :=
    fun he => hp'.2 _ _ (hq'.2 _ _ he)
  change (decide (p (q a) = p (q b) → a = b) &&
    decide (H a b = true → H (p (q a)) (p (q b)) = true)) = true
  rw [decide_eq_true hi, decide_eq_true he]
  rfl

/-- Transport the concrete forbidden rule through any checked cycle map.
Neighbor lists are available uniformly at every high vertex, so the
transport also changes the parents' neighbor lists, not only the masks. -/
theorem real13970_transported_forbidden {V : Type}
    (p : Fin 17 → Fin 17) (hp : checkCycleMap cycle17 p = true)
    (G : V → V → Prop) (lab : Fin 17 → V) (s t : V)
    (N : Fin 17 → List V)
    (hG : ∀ x y, G x y → G y x)
    (hL : ∀ a b, lab a = lab b → a = b)
    (hC : ∀ a b, cycle17 a b = true → G (lab a) (lab b))
    (hst : s ≠ t) (hs : ∀ a, lab a ≠ s) (ht : ∀ a, lab a ≠ t)
    (hdeg : ∀ a, (N a).Nodup ∧ 17 ≤ (N a).length)
    (hN : ∀ a v, v ∈ N a → G (lab a) v)
    (hfree : ¬ ∃ g : Fin 17 → V, (∀ a b, g a = g b → a = b) ∧
      (∀ a b, real13970Original a b = true → G (g a) (g b))) :
    ¬ ((∀ a ∈ ([0,4,1,2] : List (Fin 17)).map p, G s (lab a)) ∧
       (∀ b ∈ ([15,3] : List (Fin 17)).map p, G t (lab b))) := by
  intro h
  have hh := checkCycleMap_sound cycle17 p hp
  apply real13970_generic_forbidden G (fun a => lab (p a)) s t
    (fun i => N (p (real13970Map (real13970ParentIndex i))))
    hG (fun a b he => hh.1 a b (hL _ _ he))
    (fun a b he => hC _ _ (hh.2 a b he)) hst
    (fun a => hs (p a)) (fun a => ht (p a))
    (fun i => hdeg _) (fun i v hv => hN _ v hv) hfree
  constructor
  · intro a ha
    exact h.1 (p a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · intro a ha
    exact h.2 (p a) (List.mem_map.mpr ⟨a, ha, rfl⟩)

-- An independent branch of the argument: exhaustive finite mask lists.
def maskSubsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: as => maskSubsets as ++ (maskSubsets as).map (List.cons a)

theorem filter_mem_maskSubsets {α : Type} (p : α → Bool) (xs : List α) :
    xs.filter p ∈ maskSubsets xs := by
  induction xs with
  | nil => simp [maskSubsets]
  | cons a as ih =>
    cases h : p a
    · simp only [List.filter_cons, h, Bool.false_eq_true, if_false, maskSubsets]
      exact List.mem_append.mpr (Or.inl ih)
    · simp only [List.filter_cons, h, if_true, maskSubsets]
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨as.filter p, ih, rfl⟩))

def maskSubset {c : Nat} (A B : List (Fin c)) : Bool :=
  A.all (fun a => decide (a ∈ B))

theorem maskSubset_sound {c : Nat} (A B : List (Fin c))
    (h : maskSubset A B = true) : ∀ a ∈ A, a ∈ B := by
  simpa [maskSubset, List.all_eq_true] using h

def pairBlocked {c : Nat} (rules : List (List (Fin c) × List (Fin c)))
    (A B : List (Fin c)) : Bool :=
  rules.any (fun p => maskSubset p.1 A && maskSubset p.2 B)

theorem pairBlocked_sound {c : Nat}
    (rules : List (List (Fin c) × List (Fin c))) (A B : List (Fin c))
    (h : pairBlocked rules A B = true) :
    ∃ p ∈ rules, (∀ a ∈ p.1, a ∈ A) ∧ (∀ b ∈ p.2, b ∈ B) := by
  obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp h
  exact ⟨p, hp, maskSubset_sound _ _ (andTrueParts _ _ hb).1,
    maskSubset_sound _ _ (andTrueParts _ _ hb).2⟩

/-- All neighborhoods of a maximum-degree reference must either have
degree at most D, exceed the reference degree d, or be forbidden. -/
def checkReferenceBound {c : Nat}
    (rules : List (List (Fin c) × List (Fin c)))
    (A : List (Fin c)) (D : Nat) : Bool :=
  (maskSubsets (List.finRange c)).all fun B =>
    decide (B.length ≤ D) || decide (A.length < B.length) || pairBlocked rules A B

theorem checked_reference_bound {c : Nat}
    (rules : List (List (Fin c) × List (Fin c))) (A : List (Fin c))
    (D : Nat) (p : Fin c → Bool)
    (hcheck : checkReferenceBound rules A D = true)
    (hmax : ((List.finRange c).filter p).length ≤ A.length)
    (havoid : ∀ q ∈ rules, ¬ ((∀ a ∈ q.1, a ∈ A) ∧
      (∀ b ∈ q.2, b ∈ (List.finRange c).filter p))) :
    ((List.finRange c).filter p).length ≤ D := by
  let B := (List.finRange c).filter p
  have hh := List.all_eq_true.mp hcheck B (filter_mem_maskSubsets p (List.finRange c))
  by_cases hgood : B.length ≤ D
  · exact hgood
  · exfalso
    have h1 : decide (B.length ≤ D) = false := by simp [hgood]
    have hn : ¬ A.length < B.length := Nat.not_lt.mpr hmax
    have h2 : decide (A.length < B.length) = false := by simp [hn]
    have hb : pairBlocked rules A B = true := by
      simpa [h1, h2] using hh
    obtain ⟨q, hq, hA, hB⟩ := pairBlocked_sound rules A B hb
    exact havoid q hq ⟨hA, hB⟩

theorem small_reference_positive :
    checkReferenceBound (c := 2) [([0], [0]), ([0], [1])] [0] 0 = true := by
  decide +kernel

theorem small_reference_negative :
    checkReferenceBound (c := 2) [([0], [0])] [0] 0 = false := by
  decide +kernel

#print axioms checkCycleMap_sound
#print axioms rotate17_checked
#print axioms reflect17_checked
#print axioms checkedCycleMap_comp
#print axioms real13970_transported_forbidden
#print axioms filter_mem_maskSubsets
#print axioms maskSubset_sound
#print axioms pairBlocked_sound
#print axioms checked_reference_bound
#print axioms small_reference_positive
#print axioms small_reference_negative


/-- The per-reference checker and the degree-sum lemma combine into a
contradiction for the entire list of other exterior neighborhoods. -/
theorem checked_profile_degree_contradiction {c : Nat}
    (k m D : Nat) (rules : List (List (Fin c) × List (Fin c)))
    (A : List (Fin c)) (ps : List (Fin c → Bool))
    (hcheck : checkReferenceBound rules A D = true)
    (hlen : ps.length = k - 1)
    (htotal : 2 * m + A.length +
      (ps.map (fun p => ((List.finRange c).filter p).length)).sum = k * k)
    (hmax : ∀ p ∈ ps, ((List.finRange c).filter p).length ≤ A.length)
    (havoid : ∀ p ∈ ps, ∀ q ∈ rules,
      ¬ ((∀ a ∈ q.1, a ∈ A) ∧ (∀ b ∈ q.2, b ∈ (List.finRange c).filter p)))
    (hstrict : 2 * m + A.length + (k - 1) * D < k * k) : False := by
  let ds := ps.map (fun p => ((List.finRange c).filter p).length)
  have hl : ds.length = k - 1 := by simpa [ds] using hlen
  have hb : ∀ x ∈ ds, x ≤ D := by
    intro x hx
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hx
    rw [← he]
    exact checked_reference_bound rules A D p hcheck (hmax p hp) (havoid p hp)
  exact degree_certificate_sound k m A.length D ds hl htotal hb hstrict

#print axioms checked_profile_degree_contradiction


/-- A density table must cover every possible maximum neighborhood, not
just a list of candidates supplied by an external generator. -/
def checkDensityTable {c : Nat}
    (k m U : Nat) (rules : List (List (Fin c) × List (Fin c)))
    (bound : List (Fin c) → Nat) : Bool :=
  (maskSubsets (List.finRange c)).all fun A =>
    decide (U < A.length) ||
    decide (2 * m + k * A.length < k * k) ||
    (checkReferenceBound rules A (bound A) &&
      decide (2 * m + A.length + (k - 1) * bound A < k * k))

theorem checked_density_table {c : Nat}
    (k m U : Nat) (rules : List (List (Fin c) × List (Fin c)))
    (bound : List (Fin c) → Nat) (p0 : Fin c → Bool)
    (ps : List (Fin c → Bool))
    (hk : 1 ≤ k)
    (hcheck : checkDensityTable k m U rules bound = true)
    (hlen : ps.length = k - 1)
    (htotal : 2 * m + ((List.finRange c).filter p0).length +
      (ps.map (fun p => ((List.finRange c).filter p).length)).sum = k * k)
    (hcap : ((List.finRange c).filter p0).length ≤ U)
    (hmax : ∀ p ∈ ps,
      ((List.finRange c).filter p).length ≤ ((List.finRange c).filter p0).length)
    (havoid : ∀ p ∈ ps, ∀ q ∈ rules,
      ¬ ((∀ a ∈ q.1, a ∈ (List.finRange c).filter p0) ∧
         (∀ b ∈ q.2, b ∈ (List.finRange c).filter p))) : False := by
  let A := (List.finRange c).filter p0
  let ds := ps.map (fun p => ((List.finRange c).filter p).length)
  have hl : ds.length = k - 1 := by simpa [ds] using hlen
  have hb : ∀ x ∈ ds, x ≤ A.length := by
    intro x hx
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hx
    rw [← he]
    exact hmax p hp
  have hs := sum_le_length_mul ds A.length hb
  rw [hl] at hs
  have hprod : (k - 1) * A.length + A.length = k * A.length := by
    calc
      _ = ((k - 1) + 1) * A.length := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := by rw [Nat.sub_add_cancel hk]
  have ht : 2 * m + A.length + ds.sum = k * k := htotal
  have hd : k * k ≤ 2 * m + k * A.length := by omega
  have hc : ¬ U < A.length := Nat.not_lt.mpr hcap
  have hd' : ¬ 2 * m + k * A.length < k * k := Nat.not_lt.mpr hd
  have hh := List.all_eq_true.mp hcheck A (filter_mem_maskSubsets p0 (List.finRange c))
  have hboth : (checkReferenceBound rules A (bound A) &&
      decide (2 * m + A.length + (k - 1) * bound A < k * k)) = true := by
    simpa [hc, hd'] using hh
  exact checked_profile_degree_contradiction k m (bound A) rules A ps
    (andTrueParts _ _ hboth).1 hlen htotal hmax havoid
    (of_decide_eq_true (andTrueParts _ _ hboth).2)

theorem density_table_positive :
    checkDensityTable (c := 2) 2 1 1
      [([0],[0]),([0],[1]),([1],[0]),([1],[1])] (fun _ => 0) = true := by
  decide +kernel

theorem density_table_negative :
    checkDensityTable (c := 2) 2 1 1
      [([0],[0]),([0],[1]),([1],[0])] (fun _ => 0) = false := by
  decide +kernel

/-- Independent arithmetic replacement for the finite three-vertex
lemma used in the original small-order base. -/
theorem kernel_missing_pair_center3 (x y : Fin 3) (hxy : x ≠ y) :
    ∃ p : Fin 3, ∀ u v : Fin 3, u ≠ v → u ≠ p → v ≠ p →
      (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have hxyn : x.val ≠ y.val := fun he => hxy (Fin.ext he)
  let p : Fin 3 := ⟨3 - x.val - y.val, by omega⟩
  refine ⟨p, ?_⟩
  intro u v huv hup hvp
  have huvn : u.val ≠ v.val := fun he => huv (Fin.ext he)
  have hupn : u.val ≠ p.val := fun he => hup (Fin.ext he)
  have hvpn : v.val ≠ p.val := fun he => hvp (Fin.ext he)
  have hp : p.val = 3 - x.val - y.val := rfl
  have h : (u.val = x.val ∧ v.val = y.val) ∨
      (u.val = y.val ∧ v.val = x.val) := by omega
  rcases h with h | h
  · exact Or.inl ⟨Fin.ext h.1, Fin.ext h.2⟩
  · exact Or.inr ⟨Fin.ext h.1, Fin.ext h.2⟩

#print axioms checked_density_table
#print axioms density_table_positive
#print axioms density_table_negative
#print axioms kernel_missing_pair_center3


/-- Branch-and-prune checker for reference degrees. An already forbidden
prefix blocks all extensions. The two length cutoffs are exact and
do not require materializing the full powerset. -/
def checkUpper {c : Nat}
    (rules : List (List (Fin c) × List (Fin c)))
    (A : List (Fin c)) (D : Nat) (chosen : List (Fin c)) :
    List (Fin c) → Bool
  | [] =>
    if A.length < chosen.length then true
    else if chosen.length ≤ D then true
    else pairBlocked rules A chosen
  | a :: as =>
    if A.length < chosen.length then true
    else if chosen.length + (a :: as).length ≤ D then true
    else if pairBlocked rules A chosen then true
    else checkUpper rules A D chosen as &&
          checkUpper rules A D (chosen ++ [a]) as
termination_by structural rest => rest

theorem filter_length_le_plain {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    cases h : p a <;> simp [List.filter_cons, h] <;> omega

theorem checkUpper_sound {c : Nat}
    (rules : List (List (Fin c) × List (Fin c))) (A : List (Fin c))
    (D : Nat) (rest chosen : List (Fin c)) (p : Fin c → Bool)
    (hcheck : checkUpper rules A D chosen rest = true)
    (hmax : (chosen ++ rest.filter p).length ≤ A.length)
    (havoid : ∀ q ∈ rules, ¬ ((∀ a ∈ q.1, a ∈ A) ∧
      (∀ b ∈ q.2, b ∈ chosen ++ rest.filter p))) :
    (chosen ++ rest.filter p).length ≤ D := by
  induction rest generalizing chosen with
  | nil =>
    have hmax' : ¬ A.length < chosen.length := by simpa using hmax
    by_cases hcap : chosen.length ≤ D
    · simpa using hcap
    · by_cases hblock : pairBlocked rules A chosen = true
      · obtain ⟨q, hq, ha, hb⟩ := pairBlocked_sound rules A chosen hblock
        exact False.elim (havoid q hq ⟨ha, fun b hm => by simpa using hb b hm⟩)
      · simp [checkUpper, hmax', hcap, hblock] at hcheck
  | cons a as ih =>
    have hmax' : ¬ A.length < chosen.length := by
      simp only [List.length_append] at hmax
      omega
    by_cases hcap : chosen.length + (a :: as).length ≤ D
    · have hf := filter_length_le_plain p (a :: as)
      simp only [List.length_append]
      omega
    · by_cases hblock : pairBlocked rules A chosen = true
      · obtain ⟨q, hq, ha, hb⟩ := pairBlocked_sound rules A chosen hblock
        exact False.elim (havoid q hq ⟨ha, fun b hm =>
          List.mem_append.mpr (Or.inl (hb b hm))⟩)
      · have hh : (checkUpper rules A D chosen as &&
            checkUpper rules A D (chosen ++ [a]) as) = true := by
          have hcap' : ¬ chosen.length + (as.length + 1) ≤ D := by
            simpa using hcap
          simpa [checkUpper, hmax', hcap', hblock] using hcheck
        cases hp : p a
        · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false] at hmax havoid ⊢
          exact ih chosen (andTrueParts _ _ hh).1 hmax havoid
        · simp only [List.filter_cons, hp, if_true] at hmax havoid ⊢
          have he : (chosen ++ [a]) ++ as.filter p = chosen ++ a :: as.filter p := by
            simp [List.append_assoc]
          rw [← he] at hmax havoid ⊢
          exact ih (chosen ++ [a]) (andTrueParts _ _ hh).2 hmax havoid

theorem pruned_reference_bound {c : Nat}
    (rules : List (List (Fin c) × List (Fin c))) (A : List (Fin c))
    (D : Nat) (p : Fin c → Bool)
    (hcheck : checkUpper rules A D [] (List.finRange c) = true)
    (hmax : ((List.finRange c).filter p).length ≤ A.length)
    (havoid : ∀ q ∈ rules, ¬ ((∀ a ∈ q.1, a ∈ A) ∧
      (∀ b ∈ q.2, b ∈ (List.finRange c).filter p))) :
    ((List.finRange c).filter p).length ≤ D := by
  exact checkUpper_sound rules A D (List.finRange c) [] p hcheck hmax havoid

theorem pruned_reference_positive :
    checkUpper (c := 2) [([0], [0]), ([0], [1])] [0] 0 [] (List.finRange 2) = true := by
  decide +kernel

theorem pruned_reference_negative :
    checkUpper (c := 2) [([0], [0])] [0] 0 [] (List.finRange 2) = false := by
  decide +kernel

#print axioms filter_length_le_plain
#print axioms checkUpper_sound
#print axioms pruned_reference_bound
#print axioms pruned_reference_positive
#print axioms pruned_reference_negative


/-- The number of selected vertices in a finite list is an ordinary sum
of zero-one contributions. -/
def bitNat (b : Bool) : Nat := if b then 1 else 0

theorem bitNat_le_one (b : Bool) : bitNat b ≤ 1 := by
  cases b <;> decide

theorem bitNat_pair_bound (a b : Bool) (h : ¬ (a = true ∧ b = true)) :
    bitNat a + bitNat b ≤ 1 := by
  cases a <;> cases b <;> simp [bitNat] at *

theorem filter_length_cons_bit {α : Type} (p : α → Bool) (a : α) (xs : List α) :
    ((a :: xs).filter p).length = bitNat (p a) + (xs.filter p).length := by
  cases h : p a <;> simp [List.filter_cons, h, bitNat, Nat.add_comm]

/-- Eight disjoint incompatible pairs and one remaining vertex give a
degree bound of nine, without enumerating 131072 masks. -/
theorem matching17_degree_bound (q : Fin 17 → Bool)
    (h1 : ¬ (q 16 = true ∧ q 4 = true))
    (h2 : ¬ (q 1 = true ∧ q 13 = true))
    (h3 : ¬ (q 0 = true ∧ q 12 = true))
    (h4 : ¬ (q 11 = true ∧ q 6 = true))
    (h5 : ¬ (q 15 = true ∧ q 10 = true))
    (h6 : ¬ (q 8 = true ∧ q 3 = true))
    (h7 : ¬ (q 14 = true ∧ q 9 = true))
    (h8 : ¬ (q 7 = true ∧ q 2 = true)) :
    ((List.finRange 17).filter q).length ≤ 9 := by
  have hlist : List.finRange 17 =
    ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List (Fin 17)) := by
    decide +kernel
  rw [hlist]
  simp only [filter_length_cons_bit, List.filter_nil, List.length_nil]
  have b1 := bitNat_pair_bound _ _ h1
  have b2 := bitNat_pair_bound _ _ h2
  have b3 := bitNat_pair_bound _ _ h3
  have b4 := bitNat_pair_bound _ _ h4
  have b5 := bitNat_pair_bound _ _ h5
  have b6 := bitNat_pair_bound _ _ h6
  have b7 := bitNat_pair_bound _ _ h7
  have b8 := bitNat_pair_bound _ _ h8
  have b9 := bitNat_le_one (q 5)
  omega

/-- A concrete exclusion subcase for tree 13970: when the reference
exterior vertex meets all cycle labels except 0, every other exterior
vertex has cut degree at most nine. The eight pairs are certified
images of the single archived witness, not asserted as forbidden. -/
theorem real13970_reference16_bound {V : Type}
    (G : V → V → Prop) (lab : Fin 17 → V) (s t : V)
    (N : Fin 17 → List V) (q : Fin 17 → Bool)
    (hG : ∀ x y, G x y → G y x)
    (hL : ∀ a b, lab a = lab b → a = b)
    (hC : ∀ a b, cycle17 a b = true → G (lab a) (lab b))
    (hst : s ≠ t) (hs : ∀ a, lab a ≠ s) (ht : ∀ a, lab a ≠ t)
    (hdeg : ∀ a, (N a).Nodup ∧ 17 ≤ (N a).length)
    (hN : ∀ a v, v ∈ N a → G (lab a) v)
    (hS : ∀ a : Fin 17, a ≠ 0 → G s (lab a))
    (hq : ∀ a, q a = true → G t (lab a))
    (hfree : ¬ ∃ g : Fin 17 → V, (∀ a b, g a = g b → a = b) ∧
      (∀ a b, real13970Original a b = true → G (g a) (g b))) :
    ((List.finRange 17).filter q).length ≤ 9 := by
  have forbid (p : Fin 17 → Fin 17) (hp : checkCycleMap cycle17 p = true)
      (ha : (([0,4,1,2] : List (Fin 17)).map p).all (fun a => decide (a ≠ 0)) = true) :
      ¬ (q (p 15) = true ∧ q (p 3) = true) := by
    intro hb
    apply real13970_transported_forbidden p hp G lab s t N
      hG hL hC hst hs ht hdeg hN hfree
    constructor
    · intro a hm
      exact hS a (of_decide_eq_true (List.all_eq_true.mp ha a hm))
    · intro b hm
      have hm' : b = p 15 ∨ b = p 3 := by simpa using hm
      rcases hm' with rfl | rfl
      · exact hq _ hb.1
      · exact hq _ hb.2
  have fr (j : Fin 17) : checkCycleMap cycle17
      (fun a => rotate17 j (reflect17 a)) = true :=
    checkedCycleMap_comp cycle17 (rotate17 j) reflect17
      (rotate17_checked j) reflect17_checked
  have b1 := forbid (rotate17 1) (rotate17_checked 1) (by decide +kernel)
  have b2 := forbid (fun a => rotate17 0 (reflect17 a)) (fr 0) (by decide +kernel)
  have b3 := forbid (fun a => rotate17 16 (reflect17 a)) (fr 16) (by decide +kernel)
  have b4 := forbid (fun a => rotate17 10 (reflect17 a)) (fr 10) (by decide +kernel)
  have b5 := forbid (fun a => rotate17 14 (reflect17 a)) (fr 14) (by decide +kernel)
  have b6 := forbid (fun a => rotate17 7 (reflect17 a)) (fr 7) (by decide +kernel)
  have b7 := forbid (fun a => rotate17 13 (reflect17 a)) (fr 13) (by decide +kernel)
  have b8 := forbid (fun a => rotate17 6 (reflect17 a)) (fr 6) (by decide +kernel)
  exact matching17_degree_bound q b1 b2 b3 b4 b5 b6 b7 b8

/-- Arithmetic closes the degree-16 reference subcase at m=63 and 64. -/
theorem real13970_reference16_density (m : Nat) (ds : List Nat)
    (hm : m = 63 ∨ m = 64) (hlen : ds.length = 16)
    (hbound : ∀ x ∈ ds, x ≤ 9)
    (htotal : 2*m + 16 + ds.sum = 289) : False := by
  have hs := sum_le_length_mul ds 9 hbound
  rw [hlen] at hs
  rcases hm with h | h <;> omega

#print axioms bitNat_le_one
#print axioms bitNat_pair_bound
#print axioms filter_length_cons_bit
#print axioms matching17_degree_bound
#print axioms real13970_reference16_bound
#print axioms real13970_reference16_density


def unrotate17 (s a : Fin 17) : Fin 17 :=
  ⟨(a.val + 17 - s.val) % 17, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rotate17_inverse (s a : Fin 17) :
    rotate17 s (unrotate17 s a) = a := by
  have h : (List.finRange 17).all (fun x =>
    (List.finRange 17).all (fun y =>
      decide (rotate17 x (unrotate17 x y) = y))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h s (List.mem_finRange s)) a (List.mem_finRange a))

theorem rotate17_zero (s : Fin 17) : rotate17 s 0 = s := by
  apply Fin.ext
  change (0 + s.val) % 17 = s.val
  simp [Nat.mod_eq_of_lt s.isLt]

theorem filter_nodup_plain {α : Type} (p : α → Bool) (xs : List α)
    (h : xs.Nodup) : (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have hparts : a ∉ as ∧ as.Nodup := by simpa using h
    cases he : p a
    · simpa [List.filter_cons, he] using ih hparts.2
    · have ht := ih hparts.2
      have ha : a ∉ as.filter p := by
        intro hm
        exact hparts.1 (List.mem_filter.mp hm).1
      simpa [List.filter_cons, he] using
        (show (a :: as.filter p).Nodup from List.nodup_cons.mpr ⟨ha, ht⟩)

theorem rotate17_count_le (s : Fin 17) (q : Fin 17 → Bool) :
    ((List.finRange 17).filter q).length ≤
      ((List.finRange 17).filter (fun a => q (rotate17 s a))).length := by
  let xs := (List.finRange 17).filter q
  let ys := (List.finRange 17).filter (fun a => q (rotate17 s a))
  have hn : xs.Nodup := filter_nodup_plain q (List.finRange 17) (by decide +kernel)
  have hsub : xs ⊆ ys.map (rotate17 s) := by
    intro a ha
    have hq := (List.mem_filter.mp ha).2
    refine List.mem_map.mpr ⟨unrotate17 s a, ?_, rotate17_inverse s a⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _, ?_⟩
    change q (rotate17 s (unrotate17 s a)) = true
    rw [rotate17_inverse]
    exact hq
  have hh := distinct_subset_length xs (ys.map (rotate17 s)) hn hsub
  simpa [xs, ys] using hh

/-- The degree-sixteen exclusion is independent of the cycle labeling. -/
theorem real13970_reference16_any_label {V : Type}
    (G : V → V → Prop) (lab : Fin 17 → V) (s t : V)
    (missing : Fin 17) (N : Fin 17 → List V) (q : Fin 17 → Bool)
    (hG : ∀ x y, G x y → G y x)
    (hL : ∀ a b, lab a = lab b → a = b)
    (hC : ∀ a b, cycle17 a b = true → G (lab a) (lab b))
    (hst : s ≠ t) (hs : ∀ a, lab a ≠ s) (ht : ∀ a, lab a ≠ t)
    (hdeg : ∀ a, (N a).Nodup ∧ 17 ≤ (N a).length)
    (hN : ∀ a v, v ∈ N a → G (lab a) v)
    (hS : ∀ a : Fin 17, a ≠ missing → G s (lab a))
    (hq : ∀ a, q a = true → G t (lab a))
    (hfree : ¬ ∃ g : Fin 17 → V, (∀ a b, g a = g b → a = b) ∧
      (∀ a b, real13970Original a b = true → G (g a) (g b))) :
    ((List.finRange 17).filter q).length ≤ 9 := by
  let p := rotate17 missing
  have hp := checkCycleMap_sound cycle17 p (rotate17_checked missing)
  have hS' : ∀ a : Fin 17, a ≠ 0 → G s (lab (p a)) := by
    intro a ha
    apply hS
    intro he
    have he' : p a = p 0 := he.trans (rotate17_zero missing).symm
    exact ha (hp.1 _ _ he')
  have hh := real13970_reference16_bound G (fun a => lab (p a)) s t
    (fun a => N (p a)) (fun a => q (p a)) hG
    (fun a b he => hp.1 a b (hL _ _ he))
    (fun a b he => hC _ _ (hp.2 _ _ he)) hst
    (fun a => hs (p a)) (fun a => ht (p a))
    (fun a => hdeg (p a)) (fun a v hv => hN (p a) v hv)
    hS' (fun a ha => hq (p a) ha) hfree
  exact Nat.le_trans (rotate17_count_le missing q) hh

/-- Assemble the two density subcases on an arbitrary host with a
Hamiltonian high side. The actual cut-degree identity is explicit. -/
theorem real13970_reference16_host_exclusion {V : Type}
    (G : V → V → Prop) (lab : Fin 17 → V) (s : V)
    (missing : Fin 17) (N : Fin 17 → List V)
    (ts : List V) (q : V → Fin 17 → Bool) (m : Nat)
    (hm : m = 63 ∨ m = 64)
    (hG : ∀ x y, G x y → G y x)
    (hL : ∀ a b, lab a = lab b → a = b)
    (hC : ∀ a b, cycle17 a b = true → G (lab a) (lab b))
    (hs : ∀ a, lab a ≠ s)
    (hst : ∀ t ∈ ts, s ≠ t) (ht : ∀ t ∈ ts, ∀ a, lab a ≠ t)
    (hdeg : ∀ a, (N a).Nodup ∧ 17 ≤ (N a).length)
    (hN : ∀ a v, v ∈ N a → G (lab a) v)
    (hS : ∀ a : Fin 17, a ≠ missing → G s (lab a))
    (hq : ∀ t ∈ ts, ∀ a, q t a = true → G t (lab a))
    (hlen : ts.length = 16)
    (htotal : 2*m + 16 +
      (ts.map (fun t => ((List.finRange 17).filter (q t)).length)).sum = 289)
    (hfree : ¬ ∃ g : Fin 17 → V, (∀ a b, g a = g b → a = b) ∧
      (∀ a b, real13970Original a b = true → G (g a) (g b))) : False := by
  let ds := ts.map (fun t => ((List.finRange 17).filter (q t)).length)
  have hl : ds.length = 16 := by simpa [ds] using hlen
  have hb : ∀ x ∈ ds, x ≤ 9 := by
    intro x hx
    obtain ⟨t, hmem, he⟩ := List.mem_map.mp hx
    rw [← he]
    exact real13970_reference16_any_label G lab s t missing N (q t)
      hG hL hC (hst t hmem) hs (ht t hmem) hdeg hN hS (hq t hmem) hfree
  exact real13970_reference16_density m ds hm hl hb htotal

#print axioms rotate17_inverse
#print axioms rotate17_zero
#print axioms filter_nodup_plain
#print axioms rotate17_count_le
#print axioms real13970_reference16_any_label
#print axioms real13970_reference16_host_exclusion


/-- A complement-search certificate. To avoid a forbidden subset W,
at least one of its elements must be missing. Branch only on that
element, rather than on all possible neighborhoods. -/
def disjointMask {c : Nat} (W M : List (Fin c)) : Bool :=
  W.all (fun a => decide (a ∉ M))

def firstDisjoint {c : Nat} (M : List (Fin c)) :
    List (List (Fin c)) → Option (List (Fin c))
  | [] => none
  | W :: Ws => if disjointMask W M then some W else firstDisjoint M Ws

theorem firstDisjoint_sound {c : Nat} (M : List (Fin c))
    (rules : List (List (Fin c))) (W : List (Fin c))
    (h : firstDisjoint M rules = some W) :
    W ∈ rules ∧ disjointMask W M = true := by
  induction rules with
  | nil => simp [firstDisjoint] at h
  | cons X Xs ih =>
    by_cases hx : disjointMask X M = true
    · have he : X = W := by simpa [firstDisjoint, hx] using h
      subst W
      exact ⟨List.mem_cons.mpr (Or.inl rfl), hx⟩
    · have hr : firstDisjoint M Xs = some W := by
        simpa [firstDisjoint, hx] using h
      have hh := ih hr
      exact ⟨List.mem_cons.mpr (Or.inr hh.1), hh.2⟩

def checkHitting {c : Nat} (rules : List (List (Fin c)))
    (M : List (Fin c)) : Nat → Bool
  | 0 => (firstDisjoint M rules).isSome
  | fuel + 1 =>
    match firstDisjoint M rules with
    | none => false
    | some W => W.all (fun a => checkHitting rules (a :: M) fuel)
termination_by structural fuel => fuel

theorem false_member_of_not_all {α : Type} (p : α → Bool) (W : List α)
    (h : ¬ ∀ a ∈ W, p a = true) : ∃ a ∈ W, p a = false := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro a ha
  cases hp : p a
  · exact False.elim (hn ⟨a, ha, hp⟩)
  · rfl

theorem filter_complement_length {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun a => !(p a))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    cases hp : p a <;> simp [List.filter_cons, hp] <;> omega

theorem checkHitting_sound {c : Nat} (rules : List (List (Fin c)))
    (p : Fin c → Bool) (M : List (Fin c)) (fuel : Nat)
    (hcheck : checkHitting rules M fuel = true)
    (hnodup : M.Nodup)
    (hfalse : ∀ a ∈ M, p a = false)
    (hcount : ((List.finRange c).filter (fun a => !(p a))).length ≤
      M.length + fuel)
    (havoid : ∀ W ∈ rules, ∃ a ∈ W, p a = false) : False := by
  induction fuel generalizing M with
  | zero =>
    cases he : firstDisjoint M rules with
    | none => simp [checkHitting, he] at hcheck
    | some W =>
      have hh := firstDisjoint_sound M rules W he
      obtain ⟨a, ha, hp⟩ := havoid W hh.1
      have hnot : a ∉ M := of_decide_eq_true (List.all_eq_true.mp hh.2 a ha)
      have hn : (a :: M).Nodup := List.nodup_cons.mpr ⟨hnot, hnodup⟩
      have hsub : (a :: M) ⊆ (List.finRange c).filter (fun b => !(p b)) := by
        intro b hb
        apply List.mem_filter.mpr
        refine ⟨List.mem_finRange b, ?_⟩
        rcases List.mem_cons.mp hb with h | h
        · subst b
          simp [hp]
        · simp [hfalse b h]
      have hb := distinct_subset_length (a :: M) _ hn hsub
      simp only [List.length_cons] at hb
      omega
  | succ fuel ih =>
    cases he : firstDisjoint M rules with
    | none => simp [checkHitting, he] at hcheck
    | some W =>
      have hh := firstDisjoint_sound M rules W he
      obtain ⟨a, ha, hp⟩ := havoid W hh.1
      have hnot : a ∉ M := of_decide_eq_true (List.all_eq_true.mp hh.2 a ha)
      have hstep : W.all (fun b => checkHitting rules (b :: M) fuel) = true := by
        simpa [checkHitting, he] using hcheck
      apply ih (a :: M) (List.all_eq_true.mp hstep a ha)
        (List.nodup_cons.mpr ⟨hnot, hnodup⟩)
      · intro b hb
        rcases List.mem_cons.mp hb with h | h
        · subst b
          exact hp
        · exact hfalse b h
      · simp only [List.length_cons]
        omega

theorem checked_complement_bound {c : Nat} (rules : List (List (Fin c)))
    (p : Fin c → Bool) (fuel : Nat)
    (hcheck : checkHitting rules [] fuel = true)
    (havoid : ∀ W ∈ rules, ¬ ∀ a ∈ W, p a = true) :
    c < ((List.finRange c).filter p).length + fuel + 1 → False := by
  intro hlarge
  have he := filter_complement_length p (List.finRange c)
  have hc : (List.finRange c).length = c := by simp
  have hmiss : ((List.finRange c).filter (fun a => !(p a))).length ≤
      ([] : List (Fin c)).length + fuel := by
    simp only [List.length_nil, Nat.zero_add]
    omega
  exact checkHitting_sound rules p [] fuel hcheck (by simp)
    (by simp) hmiss (fun W hW => false_member_of_not_all p W (havoid W hW))

theorem complement_checker_positive :
    checkHitting (c := 4) [[0,1],[2,3]] [] 1 = true := by decide +kernel

theorem complement_checker_negative :
    checkHitting (c := 4) [[0,1],[1,2]] [] 1 = false := by decide +kernel

#print axioms firstDisjoint_sound
#print axioms false_member_of_not_all
#print axioms filter_complement_length
#print axioms checkHitting_sound
#print axioms checked_complement_bound
#print axioms complement_checker_positive
#print axioms complement_checker_negative


/-- A fully labeled target layout; the static checker checks original
edges and decoding before the host-dependent witness is used. -/
structure Layout17 (r n : Nat) where
  label : Sum (Fin r) (Sum Bool (Fin n)) → Nat
  parent : Fin r → Fin n

def layoutAdj {r n : Nat} (L : Layout17 r n)
    (a b : Sum (Fin r) (Sum Bool (Fin n))) : Bool :=
  decide ((L.label a, L.label b) ∈ real13970Edges ∨
          (L.label b, L.label a) ∈ real13970Edges)

def layoutDecode {r n : Nat} (L : Layout17 r n) (a : Fin 17) :
    Sum (Fin r) (Sum Bool (Fin n)) :=
  let xs : List (Sum (Fin r) (Sum Bool (Fin n))) :=
    (List.finRange r).map Sum.inl ++ (placedVertices n).map Sum.inr
  (xs.find? (fun v => decide (L.label v = a.val))).getD (.inr (.inl false))

def LayoutOK {r n : Nat} (L : Layout17 r n) : Prop :=
  checkDecode real13970Original (layoutAdj L) (layoutDecode L) = true ∧
  checkOmitted (coreOf (layoutAdj L)) = true ∧
  checkLeafParents (layoutAdj L) L.parent = true ∧
  checkLeafIndependent (layoutAdj L) = true ∧
  (placedVertices n).length + r ≤ 17

def layoutZero : Layout17 5 10 where
  label
    | .inl i => ([5,7,9,14,16] : List Nat)[i.val]!
    | .inr (.inl false) => 2
    | .inr (.inl true) => 0
    | .inr (.inr i) => ([1,3,4,6,8,10,11,12,13,15] : List Nat)[i.val]!
  parent i := ([2,3,4,8,9] : List (Fin 10))[i.val]!

def layoutEleven : Layout17 5 10 where
  label
    | .inl i => ([5,7,9,14,16] : List Nat)[i.val]!
    | .inr (.inl false) => 2
    | .inr (.inl true) => 11
    | .inr (.inr i) => ([0,1,3,4,6,8,10,12,13,15] : List Nat)[i.val]!
  parent i := ([3,4,5,8,9] : List (Fin 10))[i.val]!

def layoutFifteen : Layout17 4 11 where
  label := real13970FullVertex
  parent := real13970ParentIndex

theorem layoutZero_ok : LayoutOK layoutZero := by
  unfold LayoutOK
  decide +kernel

theorem layoutEleven_ok : LayoutOK layoutEleven := by
  unfold LayoutOK
  decide +kernel

theorem layoutFifteen_ok : LayoutOK layoutFifteen := by
  unfold LayoutOK
  decide +kernel

/-- All host assumptions used by the Hamiltonian certificates, except
for the choice of the two distinct exterior vertices. -/
structure HamiltonHost17 (V : Type) where
  adj : V → V → Prop
  lab : Fin 17 → V
  neighbors : Fin 17 → List V
  symm : ∀ x y, adj x y → adj y x
  injective : ∀ a b, lab a = lab b → a = b
  cycle : ∀ a b, cycle17 a b = true → adj (lab a) (lab b)
  degree : ∀ a, (neighbors a).Nodup ∧ 17 ≤ (neighbors a).length
  neighbor : ∀ a v, v ∈ neighbors a → adj (lab a) v
  avoid : ¬ ∃ g : Fin 17 → V, (∀ a b, g a = g b → a = b) ∧
    (∀ a b, real13970Original a b = true → adj (g a) (g b))

inductive WitnessKind17 where
  | zero | eleven | fifteen

structure PairWitness17 where
  kind : WitnessKind17
  positions : List (Fin 17)
  req : List (Fin 17)

def witnessMap17 {n : Nat} (w : PairWitness17) (i : Fin n) : Fin 17 :=
  w.positions[i.val]!

def checkWitnessFor17 {r n : Nat} (L : Layout17 r n)
    (h : Fin 17) (w : PairWitness17) : Bool :=
  checkPlaced (coreOf (layoutAdj L)) cycle17 (witnessMap17 (n := n) w) &&
    (checkRequirements (coreOf (layoutAdj L)) (witnessMap17 (n := n) w) false w.req &&
     checkRequirements (coreOf (layoutAdj L)) (witnessMap17 (n := n) w) true [0,h])

def checkWitness17 (h : Fin 17) (w : PairWitness17) : Bool :=
  match w.kind with
  | .zero => checkWitnessFor17 layoutZero h w
  | .eleven => checkWitnessFor17 layoutEleven h w
  | .fifteen => checkWitnessFor17 layoutFifteen h w

theorem witnessFor17_sound {r n : Nat} {V : Type}
    (L : Layout17 r n) (hL : LayoutOK L) (h : Fin 17) (w : PairWitness17)
    (H : HamiltonHost17 V) (s t : V)
    (hcheck : checkWitnessFor17 L h w = true)
    (hst : s ≠ t) (hs : ∀ a, H.lab a ≠ s) (ht : ∀ a, H.lab a ≠ t) :
    ¬ ((∀ a ∈ w.req, H.adj s (H.lab a)) ∧
       (∀ b ∈ ([0,h] : List (Fin 17)), H.adj t (H.lab b))) := by
  have hh := andTrueParts _ _ hcheck
  have hr := andTrueParts _ _ hh.2
  have hsym : ∀ a b, layoutAdj L a b = true → layoutAdj L b a = true := by
    intro a b he
    unfold layoutAdj at *
    exact decide_eq_true ((of_decide_eq_true he).elim Or.inr Or.inl)
  exact checked_full_pair_rule_sound real13970Original (layoutAdj L) (layoutDecode L)
    cycle17 (witnessMap17 w) L.parent w.req [0,h] H.adj H.lab s t
    (fun i => H.neighbors (witnessMap17 w (L.parent i)))
    hL.1 hh.1 hL.2.1 hr.1 hr.2 hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2
    hsym H.symm H.injective H.cycle hst hs ht
    (fun i => H.degree _) (fun i v hv => H.neighbor _ v hv) H.avoid

theorem witness17_sound {V : Type} (h : Fin 17) (w : PairWitness17)
    (H : HamiltonHost17 V) (s t : V)
    (hcheck : checkWitness17 h w = true)
    (hst : s ≠ t) (hs : ∀ a, H.lab a ≠ s) (ht : ∀ a, H.lab a ≠ t) :
    ¬ ((∀ a ∈ w.req, H.adj s (H.lab a)) ∧
       (∀ b ∈ ([0,h] : List (Fin 17)), H.adj t (H.lab b))) := by
  cases w with
  | mk kind positions req =>
    cases kind
    · exact witnessFor17_sound layoutZero layoutZero_ok h _ H s t hcheck hst hs ht
    · exact witnessFor17_sound layoutEleven layoutEleven_ok h _ H s t hcheck hst hs ht
    · exact witnessFor17_sound layoutFifteen layoutFifteen_ok h _ H s t hcheck hst hs ht

#print axioms layoutZero_ok
#print axioms layoutEleven_ok
#print axioms layoutFifteen_ok
#print axioms witnessFor17_sound
#print axioms witness17_sound

/-- Explicit witness records, grouped by canonical pair distance. -/
def witnesses17 : Nat → List PairWitness17
  | 2 => [
      ⟨.zero, [0,6,7,8,9,2,3,4,5,1], [0,6,8,9]⟩,
      ⟨.zero, [2,3,4,5,7,0,16,15,14,1], [2,3,5,7]⟩,
      ⟨.eleven, [16,15,4,5,10,11,0,2,3,1], [4,10,11,15]⟩,
      ⟨.zero, [0,12,13,14,16,2,3,4,5,1], [0,12,14,16]⟩,
      ⟨.zero, [2,6,7,8,9,0,16,15,14,1], [2,6,8,9]⟩,
      ⟨.eleven, [16,15,5,6,7,8,0,2,3,1], [5,7,8,15]⟩,
      ⟨.eleven, [3,4,5,6,7,8,2,0,16,1], [4,5,7,8]⟩
    ]
  | 3 => [
      ⟨.zero, [0,7,8,1,9,3,4,5,6,2], [0,1,7,9]⟩,
      ⟨.zero, [3,4,5,2,6,0,16,15,14,1], [2,3,4,6]⟩,
      ⟨.eleven, [16,15,5,6,8,10,0,3,4,1], [5,8,10,15]⟩,
      ⟨.zero, [0,11,12,13,14,3,4,5,6,2], [0,11,13,14]⟩,
      ⟨.fifteen, [2,1,11,10,12,16,3,4,5,6,0], [1,11,12,16]⟩,
      ⟨.zero, [3,7,8,12,13,0,16,15,14,1], [3,7,12,13]⟩,
      ⟨.eleven, [4,5,9,10,14,16,3,0,1,2], [5,9,14,16]⟩,
      ⟨.eleven, [1,2,6,7,8,12,0,3,4,16], [2,6,8,12]⟩,
      ⟨.eleven, [16,15,4,5,9,10,0,3,2,1], [4,9,10,15]⟩,
      ⟨.fifteen, [2,1,8,9,13,16,3,4,5,6,0], [1,8,13,16]⟩,
      ⟨.eleven, [2,1,5,6,7,14,3,0,16,4], [1,5,7,14]⟩,
      ⟨.zero, [0,7,8,11,16,3,4,5,6,2], [0,7,11,16]⟩,
      ⟨.zero, [3,5,6,9,12,0,16,15,14,1], [3,5,9,12]⟩,
      ⟨.eleven, [1,2,6,7,10,15,0,3,4,16], [2,6,10,15]⟩,
      ⟨.zero, [0,10,11,1,12,3,4,5,6,2], [0,1,10,12]⟩
    ]
  | 4 => [
      ⟨.zero, [0,6,7,8,9,4,3,2,1,5], [0,6,8,9]⟩,
      ⟨.zero, [4,5,6,7,10,0,1,2,3,16], [4,5,7,10]⟩,
      ⟨.eleven, [1,2,11,12,3,13,0,4,5,16], [2,3,11,13]⟩,
      ⟨.zero, [0,12,13,14,15,4,3,2,1,5], [0,12,14,15]⟩,
      ⟨.fifteen, [3,2,8,9,1,16,4,5,6,7,0], [1,2,8,16]⟩,
      ⟨.eleven, [5,6,9,10,12,16,4,0,1,3], [6,9,12,16]⟩,
      ⟨.eleven, [5,6,1,2,14,15,4,0,16,3], [1,6,14,15]⟩,
      ⟨.zero, [0,8,9,11,13,4,3,2,1,5], [0,8,11,13]⟩,
      ⟨.eleven, [16,15,3,2,8,9,0,4,5,1], [3,8,9,15]⟩
    ]
  | 5 => [
      ⟨.zero, [0,7,8,1,9,5,4,3,2,6], [0,1,7,9]⟩,
      ⟨.zero, [5,6,7,4,8,0,1,2,3,16], [4,5,6,8]⟩,
      ⟨.eleven, [1,2,3,4,10,11,0,5,6,16], [2,3,10,11]⟩,
      ⟨.eleven, [16,15,12,11,13,14,0,5,6,1], [12,13,14,15]⟩,
      ⟨.zero, [0,8,9,10,16,5,4,3,2,6], [0,8,10,16]⟩,
      ⟨.eleven, [4,3,7,8,12,16,5,0,1,6], [3,7,12,16]⟩,
      ⟨.zero, [5,9,10,11,13,0,1,2,3,16], [5,9,11,13]⟩,
      ⟨.eleven, [1,2,4,3,14,15,0,5,6,16], [2,4,14,15]⟩,
      ⟨.eleven, [1,2,4,3,12,13,0,5,6,16], [2,4,12,13]⟩,
      ⟨.eleven, [16,15,3,2,6,14,0,5,4,1], [3,6,14,15]⟩,
      ⟨.eleven, [6,7,1,2,10,11,5,0,16,4], [1,7,10,11]⟩,
      ⟨.fifteen, [4,3,1,2,9,16,5,6,7,8,0], [1,3,9,16]⟩,
      ⟨.zero, [5,2,3,6,7,0,16,15,14,1], [2,5,6,7]⟩,
      ⟨.zero, [0,3,2,11,13,5,6,7,8,4], [0,3,11,13]⟩,
      ⟨.zero, [5,9,8,10,12,0,1,2,3,16], [5,9,10,12]⟩,
      ⟨.zero, [0,8,9,1,11,5,4,3,2,6], [0,1,8,11]⟩
    ]
  | 6 => [
      ⟨.zero, [0,1,2,8,9,6,5,4,3,7], [0,1,8,9]⟩,
      ⟨.zero, [6,4,5,7,10,0,1,2,3,16], [4,6,7,10]⟩,
      ⟨.eleven, [1,2,3,4,5,11,0,6,7,16], [2,3,5,11]⟩,
      ⟨.eleven, [16,15,12,11,13,14,0,6,7,1], [12,13,14,15]⟩,
      ⟨.zero, [0,2,1,10,16,6,5,4,3,7], [0,2,10,16]⟩,
      ⟨.eleven, [5,4,3,2,8,16,6,0,1,7], [3,4,8,16]⟩,
      ⟨.zero, [6,5,4,9,12,0,1,2,3,16], [5,6,9,12]⟩,
      ⟨.eleven, [16,15,7,8,9,11,0,6,5,1], [7,9,11,15]⟩,
      ⟨.eleven, [5,4,1,2,11,13,6,0,16,7], [1,4,11,13]⟩,
      ⟨.zero, [6,8,9,7,14,0,1,2,3,16], [6,7,8,14]⟩,
      ⟨.zero, [0,1,2,3,15,6,7,8,9,5], [0,1,3,15]⟩,
      ⟨.eleven, [1,2,9,8,10,14,0,6,7,16], [2,9,10,14]⟩,
      ⟨.zero, [0,11,10,12,16,6,5,4,3,7], [0,11,12,16]⟩,
      ⟨.eleven, [1,2,8,9,10,12,0,6,7,16], [2,8,10,12]⟩,
      ⟨.zero, [0,9,10,13,14,6,5,4,3,7], [0,9,13,14]⟩,
      ⟨.zero, [6,5,4,7,13,0,1,2,3,16], [5,6,7,13]⟩,
      ⟨.eleven, [16,15,3,4,5,9,0,6,7,1], [3,5,9,15]⟩,
      ⟨.eleven, [7,8,3,4,9,10,6,0,1,5], [3,8,9,10]⟩
    ]
  | 7 => [
      ⟨.zero, [0,1,2,3,9,7,6,5,4,8], [0,1,3,9]⟩,
      ⟨.zero, [7,4,5,6,8,0,1,2,3,16], [4,6,7,8]⟩,
      ⟨.eleven, [1,2,5,6,10,11,0,7,8,16], [2,5,10,11]⟩,
      ⟨.eleven, [16,15,12,11,13,14,0,7,8,1], [12,13,14,15]⟩,
      ⟨.zero, [0,2,3,12,16,7,6,5,4,8], [0,2,12,16]⟩,
      ⟨.eleven, [6,5,3,4,13,16,7,0,1,8], [3,5,13,16]⟩,
      ⟨.eleven, [8,9,10,11,14,16,7,0,1,6], [9,10,14,16]⟩,
      ⟨.zero, [0,4,5,11,15,7,8,9,10,6], [0,4,11,15]⟩,
      ⟨.eleven, [8,9,1,2,11,12,7,0,16,6], [1,9,11,12]⟩,
      ⟨.eleven, [1,2,3,4,6,15,0,7,8,16], [2,3,6,15]⟩,
      ⟨.zero, [7,5,6,8,14,0,1,2,3,16], [5,7,8,14]⟩,
      ⟨.zero, [0,1,2,10,13,7,6,5,4,8], [0,1,10,13]⟩,
      ⟨.zero, [7,3,4,10,12,0,16,15,14,1], [3,7,10,12]⟩,
      ⟨.eleven, [1,2,5,4,6,9,0,7,8,16], [2,5,6,9]⟩,
      ⟨.eleven, [1,2,3,4,11,13,0,7,8,16], [2,3,11,13]⟩,
      ⟨.eleven, [6,5,3,4,10,14,7,0,1,8], [3,5,10,14]⟩,
      ⟨.zero, [7,8,9,13,15,0,1,2,3,16], [7,8,13,15]⟩
    ]
  | 8 => [
      ⟨.zero, [0,1,2,3,4,8,7,6,5,9], [0,1,3,4]⟩,
      ⟨.zero, [8,5,6,7,9,0,1,2,3,16], [5,7,8,9]⟩,
      ⟨.eleven, [1,2,6,7,10,11,0,8,9,16], [2,6,10,11]⟩,
      ⟨.eleven, [16,15,12,11,13,14,0,8,9,1], [12,13,14,15]⟩,
      ⟨.zero, [0,2,3,12,16,8,7,6,5,9], [0,2,12,16]⟩,
      ⟨.eleven, [7,6,3,4,13,16,8,0,1,9], [3,6,13,16]⟩,
      ⟨.eleven, [9,10,4,5,14,16,8,0,1,7], [4,10,14,16]⟩,
      ⟨.zero, [8,4,5,11,15,0,1,2,3,16], [4,8,11,15]⟩,
      ⟨.eleven, [9,10,1,2,5,15,8,0,16,7], [1,5,10,15]⟩,
      ⟨.zero, [0,1,2,11,14,8,7,6,5,9], [0,1,11,14]⟩,
      ⟨.fifteen, [1,2,3,4,7,9,0,16,15,14,8], [2,3,7,9]⟩,
      ⟨.eleven, [7,6,4,3,5,12,8,0,1,9], [4,5,6,12]⟩,
      ⟨.zero, [8,3,4,11,12,0,16,15,14,1], [3,8,11,12]⟩,
      ⟨.fifteen, [16,15,6,5,7,9,0,1,2,3,8], [6,7,9,15]⟩,
      ⟨.zero, [0,2,3,13,14,8,7,6,5,9], [0,2,13,14]⟩,
      ⟨.zero, [0,4,3,10,11,8,7,6,5,9], [0,4,10,11]⟩,
      ⟨.zero, [8,4,5,6,7,0,1,2,3,16], [4,6,7,8]⟩
    ]
  | _ => []


def witnessFuel17 : Nat → Nat
  | 2 => 3
  | 4 => 4
  | _ => 5

def canonicalDistances17 : List (Fin 17) := [2,3,4,5,6,7,8]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem real13970_all_witness_rows :
    canonicalDistances17.all (fun h =>
      (witnesses17 h.val).all (checkWitness17 h)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem real13970_all_complement_covers :
    canonicalDistances17.all (fun h =>
      checkHitting ((witnesses17 h.val).map PairWitness17.req) []
        (witnessFuel17 h.val)) = true := by
  decide +kernel

/-- Two neighbors at canonical distance h force the reference degree
below the certified threshold for that distance. -/
theorem real13970_canonical_pair_bound {V : Type}
    (H : HamiltonHost17 V) (s t : V) (h : Fin 17) (p : Fin 17 → Bool)
    (hh : h ∈ canonicalDistances17)
    (hst : s ≠ t) (hs : ∀ a, H.lab a ≠ s) (ht : ∀ a, H.lab a ≠ t)
    (hp : ∀ a, p a = true → H.adj s (H.lab a))
    (h0 : H.adj t (H.lab 0)) (h1 : H.adj t (H.lab h)) :
    ((List.finRange 17).filter p).length + witnessFuel17 h.val ≤ 16 := by
  have hrows := List.all_eq_true.mp real13970_all_witness_rows h hh
  have hcover := List.all_eq_true.mp real13970_all_complement_covers h hh
  have havoid : ∀ W ∈ (witnesses17 h.val).map PairWitness17.req,
      ¬ ∀ a ∈ W, p a = true := by
    intro W hW hall
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hW
    apply witness17_sound h w H s t
      (List.all_eq_true.mp hrows w hw) hst hs ht
    constructor
    · intro a ha
      exact hp a (hall a ha)
    · intro b hb
      have he : b = 0 ∨ b = h := by simpa using hb
      rcases he with rfl | rfl
      · exact h0
      · exact h1
  have hbound := checked_complement_bound _ p (witnessFuel17 h.val) hcover havoid
  by_cases hlarge : 17 < ((List.finRange 17).filter p).length + witnessFuel17 h.val + 1
  · exact False.elim (hbound hlarge)
  · omega

#print axioms real13970_all_witness_rows
#print axioms real13970_all_complement_covers
#print axioms real13970_canonical_pair_bound


/-- Canonical orientation for a pair of cycle vertices. -/
def pairShift17 (a b : Fin 17) : Fin 17 :=
  if (unrotate17 a b).val ≤ 8 then a else b

def pairGap17 (a b : Fin 17) : Fin 17 :=
  if (unrotate17 a b).val ≤ 8 then unrotate17 a b else unrotate17 b a

theorem pairGap_positions (a b : Fin 17) :
    (rotate17 (pairShift17 a b) 0 = a ∧
     rotate17 (pairShift17 a b) (pairGap17 a b) = b) ∨
    (rotate17 (pairShift17 a b) 0 = b ∧
     rotate17 (pairShift17 a b) (pairGap17 a b) = a) := by
  by_cases h : (unrotate17 a b).val ≤ 8
  · exact Or.inl (by simp [pairShift17, pairGap17, h, rotate17_zero, rotate17_inverse])
  · exact Or.inr (by simp [pairShift17, pairGap17, h, rotate17_zero, rotate17_inverse])

def rotateHost17 {V : Type} (H : HamiltonHost17 V) (z : Fin 17) :
    HamiltonHost17 V where
  adj := H.adj
  lab a := H.lab (rotate17 z a)
  neighbors a := H.neighbors (rotate17 z a)
  symm := H.symm
  injective a b he := (checkCycleMap_sound cycle17 (rotate17 z)
    (rotate17_checked z)).1 a b (H.injective _ _ he)
  cycle a b he := H.cycle _ _ ((checkCycleMap_sound cycle17 (rotate17 z)
    (rotate17_checked z)).2 a b he)
  degree a := H.degree (rotate17 z a)
  neighbor a v hv := H.neighbor (rotate17 z a) v hv
  avoid := H.avoid

/-- Transport the canonical pair coverage to every pair of cycle labels. -/
theorem real13970_pair_bound {V : Type}
    (H : HamiltonHost17 V) (s t : V) (a b : Fin 17)
    (p : Fin 17 → Bool)
    (hh : pairGap17 a b ∈ canonicalDistances17)
    (hst : s ≠ t) (hs : ∀ a, H.lab a ≠ s) (ht : ∀ a, H.lab a ≠ t)
    (hp : ∀ a, p a = true → H.adj s (H.lab a))
    (ha : H.adj t (H.lab a)) (hb : H.adj t (H.lab b)) :
    ((List.finRange 17).filter p).length + witnessFuel17 (pairGap17 a b).val ≤ 16 := by
  let z := pairShift17 a b
  let h := pairGap17 a b
  have hpos : H.adj t (H.lab (rotate17 z 0)) ∧
      H.adj t (H.lab (rotate17 z h)) := by
    rcases pairGap_positions a b with h' | h'
    · exact ⟨h'.1 ▸ ha, h'.2 ▸ hb⟩
    · exact ⟨h'.1 ▸ hb, h'.2 ▸ ha⟩
  have hbound := real13970_canonical_pair_bound (rotateHost17 H z) s t h
    (fun x => p (rotate17 z x)) hh hst
    (fun x => hs _) (fun x => ht _)
    (fun x hx => hp _ hx) hpos.1 hpos.2
  have hle := rotate17_count_le z p
  change ((List.finRange 17).filter (fun x => p (rotate17 z x))).length +
      witnessFuel17 h.val ≤ 16 at hbound
  change ((List.finRange 17).filter p).length + witnessFuel17 h.val ≤ 16
  omega

def forbiddenDistances12 : List (Fin 17) := [3,5,6,7,8]

theorem forbiddenDistances12_fuel (a : Fin 17) (ha : a ∈ forbiddenDistances12) :
    a ∈ canonicalDistances17 ∧ witnessFuel17 a.val = 5 := by
  have h : forbiddenDistances12.all (fun a =>
    decide (a ∈ canonicalDistances17 ∧ witnessFuel17 a.val = 5)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h a ha)

def gapRules17 (ds : List (Fin 17)) :
    List (List (Fin 17) × List (Fin 17)) :=
  (List.finRange 17).flatMap fun a =>
    ((List.finRange 17).filter (fun b =>
      decide (a.val < b.val ∧ pairGap17 a b ∈ ds))).map
      (fun b => ([], [a,b]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem real13970_gap12_clique_check :
    checkUpper (gapRules17 forbiddenDistances12) (List.finRange 17)
      3 [] (List.finRange 17) = true := by
  decide +kernel

theorem gapRules17_avoid (ds : List (Fin 17)) (q : Fin 17 → Bool)
    (hpair : ∀ a b, pairGap17 a b ∈ ds → ¬ (q a = true ∧ q b = true)) :
    ∀ w ∈ gapRules17 ds, ¬ ((∀ a ∈ w.1, a ∈ List.finRange 17) ∧
      (∀ b ∈ w.2, b ∈ (List.finRange 17).filter q)) := by
  intro w hw h
  obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hw
  obtain ⟨b, hb, he⟩ := List.mem_map.mp hmem
  have hg : a.val < b.val ∧ pairGap17 a b ∈ ds :=
    of_decide_eq_true (List.mem_filter.mp hb).2
  subst w
  exact hpair a b hg.2
    ⟨(List.mem_filter.mp (h.2 a (by simp))).2,
      (List.mem_filter.mp (h.2 b (by simp))).2⟩

/-- A reference neighborhood of size at least twelve leaves every
other exterior vertex with at most three cycle neighbors. -/
theorem real13970_reference12_bound {V : Type}
    (H : HamiltonHost17 V) (s t : V) (p q : Fin 17 → Bool)
    (hst : s ≠ t) (hs : ∀ a, H.lab a ≠ s) (ht : ∀ a, H.lab a ≠ t)
    (hd : 12 ≤ ((List.finRange 17).filter p).length)
    (hp : ∀ a, p a = true → H.adj s (H.lab a))
    (hq : ∀ a, q a = true → H.adj t (H.lab a)) :
    ((List.finRange 17).filter q).length ≤ 3 := by
  have hpair : ∀ a b, pairGap17 a b ∈ forbiddenDistances12 →
      ¬ (q a = true ∧ q b = true) := by
    intro a b hg hab
    have hh := forbiddenDistances12_fuel _ hg
    have hbound := real13970_pair_bound H s t a b p hh.1 hst hs ht hp
      (hq a hab.1) (hq b hab.2)
    rw [hh.2] at hbound
    omega
  exact pruned_reference_bound (gapRules17 forbiddenDistances12)
    (List.finRange 17) 3 q real13970_gap12_clique_check
    (filter_length_le_plain q (List.finRange 17))
    (gapRules17_avoid forbiddenDistances12 q hpair)

theorem real13970_reference12_density_exclusion {V : Type}
    (H : HamiltonHost17 V) (s : V) (ts : List V)
    (p : Fin 17 → Bool) (q : V → Fin 17 → Bool) (m : Nat)
    (hm : m ≤ 84)
    (hs : ∀ a, H.lab a ≠ s)
    (hst : ∀ t ∈ ts, s ≠ t) (ht : ∀ t ∈ ts, ∀ a, H.lab a ≠ t)
    (hd : 12 ≤ ((List.finRange 17).filter p).length)
    (hp : ∀ a, p a = true → H.adj s (H.lab a))
    (hq : ∀ t ∈ ts, ∀ a, q t a = true → H.adj t (H.lab a))
    (hlen : ts.length = 16)
    (htotal : 2*m + ((List.finRange 17).filter p).length +
      (ts.map (fun t => ((List.finRange 17).filter (q t)).length)).sum = 289) :
    False := by
  let ds := ts.map (fun t => ((List.finRange 17).filter (q t)).length)
  have hl : ds.length = 16 := by simpa [ds] using hlen
  have hb : ∀ x ∈ ds, x ≤ 3 := by
    intro x hx
    obtain ⟨t, hmem, he⟩ := List.mem_map.mp hx
    rw [← he]
    exact real13970_reference12_bound H s t p (q t)
      (hst t hmem) hs (ht t hmem) hd hp (hq t hmem)
  have hsum := sum_le_length_mul ds 3 hb
  rw [hl] at hsum
  have hpmax := filter_length_le_plain p (List.finRange 17)
  have hp17 : ((List.finRange 17).filter p).length ≤ 17 := by
    simpa using hpmax
  change 2*m + ((List.finRange 17).filter p).length + ds.sum = 289 at htotal
  omega

#print axioms pairGap_positions
#print axioms real13970_pair_bound
#print axioms forbiddenDistances12_fuel
#print axioms real13970_gap12_clique_check
#print axioms gapRules17_avoid
#print axioms real13970_reference12_bound
#print axioms real13970_reference12_density_exclusion


/-- A clique of forbidden pairs contains at most one selected vertex. -/
theorem filter_one_of_pairs {c : Nat} (q : Fin c → Bool) (xs : List (Fin c))
    (hn : xs.Nodup)
    (hp : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ¬ (q a = true ∧ q b = true)) :
    (xs.filter q).length ≤ 1 := by
  have hnd := filter_nodup_plain q xs hn
  cases he : xs.filter q with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b bs =>
      rw [he] at hnd
      have hne : a ≠ b := by
        intro h
        subst b
        exact (List.nodup_cons.mp hnd).1 (by simp)
      have ha : a ∈ xs.filter q := by rw [he]; simp
      have hb : b ∈ xs.filter q := by rw [he]; simp
      have h1 := List.mem_filter.mp ha
      have h2 := List.mem_filter.mp hb
      exact False.elim (hp a h1.1 b h2.1 hne ⟨h1.2,h2.2⟩)

theorem filtered_flatten_bound {c : Nat} (q : Fin c → Bool)
    (gs : List (List (Fin c))) (h : ∀ g ∈ gs, (g.filter q).length ≤ 1) :
    (gs.flatten.filter q).length ≤ gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hg := h g (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
    simp only [List.flatten_cons, List.filter_append, List.length_append, List.length_cons]
    omega

/-- The cover need not be a partition. Explicit coverage and pairwise
incompatibility suffice, even if distinct groups overlap. -/
theorem clique_cover_bound {c : Nat} (q : Fin c → Bool)
    (gs : List (List (Fin c)))
    (hc : ∀ a : Fin c, a ∈ gs.flatten)
    (hn : ∀ g ∈ gs, g.Nodup)
    (hp : ∀ g ∈ gs, ∀ a ∈ g, ∀ b ∈ g, a ≠ b →
      ¬ (q a = true ∧ q b = true)) :
    ((List.finRange c).filter q).length ≤ gs.length := by
  have hf : (List.finRange c).Nodup := List.nodup_finRange
  have hsub : (List.finRange c).filter q ⊆ gs.flatten.filter q := by
    intro a ha
    exact List.mem_filter.mpr ⟨hc a,(List.mem_filter.mp ha).2⟩
  exact Nat.le_trans (distinct_subset_length _ _ (filter_nodup_plain q _ hf) hsub)
    (filtered_flatten_bound q gs (fun g hg => filter_one_of_pairs q g (hn g hg) (hp g hg)))

structure ShiftedRule17 where
  shift : Fin 17
  gap : Fin 17
  witness : PairWitness17

def ruleLeft17 (r : ShiftedRule17) : Fin 17 := rotate17 r.shift 0
def ruleRight17 (r : ShiftedRule17) : Fin 17 := rotate17 r.shift r.gap

def checkShiftedRule17 (A : List (Fin 17)) (r : ShiftedRule17) : Bool :=
  checkWitness17 r.gap r.witness &&
    (r.witness.req.all fun x => decide (rotate17 r.shift x ∈ A))

theorem shifted_rule_sound17 {V : Type} (H : HamiltonHost17 V) (s t : V)
    (A : List (Fin 17)) (r : ShiftedRule17) (q : Fin 17 → Bool)
    (hcheck : checkShiftedRule17 A r = true)
    (hst : s ≠ t) (hs : ∀ a, H.lab a ≠ s) (ht : ∀ a, H.lab a ≠ t)
    (hA : ∀ a ∈ A, H.adj s (H.lab a))
    (hq : ∀ a, q a = true → H.adj t (H.lab a)) :
    ¬ (q (ruleLeft17 r) = true ∧ q (ruleRight17 r) = true) := by
  intro he
  have hh := andTrueParts _ _ hcheck
  apply witness17_sound r.gap r.witness (rotateHost17 H r.shift) s t
    hh.1 hst (fun a => hs _) (fun a => ht _)
  constructor
  · intro a ha
    exact hA _ (of_decide_eq_true (List.all_eq_true.mp hh.2 a ha))
  · intro a ha
    have ha' : a = 0 ∨ a = r.gap := by simpa using ha
    rcases ha' with rfl | rfl
    · exact hq _ he.1
    · exact hq _ he.2

def connects17 (r : ShiftedRule17) (a b : Fin 17) : Bool :=
  decide ((ruleLeft17 r = a ∧ ruleRight17 r = b) ∨
          (ruleLeft17 r = b ∧ ruleRight17 r = a))

def checkCover17 (A : List (Fin 17)) (groups : List (List (Fin 17)))
    (rules : List ShiftedRule17) : Bool :=
  ((List.finRange 17).all fun a => decide (a ∈ groups.flatten)) &&
    ((rules.all (checkShiftedRule17 A)) &&
      (groups.all fun g => decide g.Nodup &&
        (g.all fun a => g.all fun b => decide (a = b) ||
          rules.any (fun r => connects17 r a b))))

theorem checked_cover17_sound {V : Type} (H : HamiltonHost17 V) (s t : V)
    (A : List (Fin 17)) (groups : List (List (Fin 17)))
    (rules : List ShiftedRule17) (q : Fin 17 → Bool)
    (hcheck : checkCover17 A groups rules = true)
    (hst : s ≠ t) (hs : ∀ a, H.lab a ≠ s) (ht : ∀ a, H.lab a ≠ t)
    (hA : ∀ a ∈ A, H.adj s (H.lab a))
    (hq : ∀ a, q a = true → H.adj t (H.lab a)) :
    ((List.finRange 17).filter q).length ≤ groups.length := by
  have hh := andTrueParts _ _ hcheck
  have hh' := andTrueParts _ _ hh.2
  apply clique_cover_bound q groups
  · intro a
    exact of_decide_eq_true (List.all_eq_true.mp hh.1 a (List.mem_finRange a))
  · intro g hg
    exact of_decide_eq_true (andTrueParts _ _ (List.all_eq_true.mp hh'.2 g hg)).1
  · intro g hg a ha b hb hne hab
    have hgroup := (andTrueParts _ _ (List.all_eq_true.mp hh'.2 g hg)).2
    have hab' := List.all_eq_true.mp (List.all_eq_true.mp hgroup a ha) b hb
    have hr : rules.any (fun r => connects17 r a b) = true := by
      simpa [hne] using hab'
    obtain ⟨r,hm,hcon⟩ := List.any_eq_true.mp hr
    have hban := shifted_rule_sound17 H s t A r q
      (List.all_eq_true.mp hh'.1 r hm) hst hs ht hA hq
    have he : (ruleLeft17 r = a ∧ ruleRight17 r = b) ∨
        (ruleLeft17 r = b ∧ ruleRight17 r = a) := of_decide_eq_true hcon
    rcases he with he | he
    · apply hban
      rw [he.1,he.2]
      exact hab
    · apply hban
      rw [he.1,he.2]
      exact ⟨hab.2,hab.1⟩

theorem cover17_reject_missing_vertices :
    checkCover17 [] [[0,1]] [] = false := by decide +kernel

theorem cover17_accept_singletons :
    checkCover17 [] ((List.finRange 17).map fun a => [a]) [] = true := by
  decide +kernel

#print axioms filter_one_of_pairs
#print axioms filtered_flatten_bound
#print axioms clique_cover_bound
#print axioms shifted_rule_sound17
#print axioms checked_cover17_sound
#print axioms cover17_reject_missing_vertices
#print axioms cover17_accept_singletons

end Erdos580.Target35Kernel
