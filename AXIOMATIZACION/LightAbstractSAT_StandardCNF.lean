import Mathlib

/-!
# Light's argument: abstract axiomatic formulation

Only primitive carriers, operations and laws are specified. No concrete
representation of certificates, productions, states, or labels is required.
The local collision and observation laws imply compression and coverage.
The cost laws must account for the entire computation, including the
construction of observations. A model satisfying these laws on standard
SAT inputs with a faithful computational cost is not constructed here.
-/
namespace LightAbstractSAT

-- Standard Boolean CNF satisfiability.
structure Literal where
  var : Nat
  positive : Bool

abbrev Clause := List Literal
abbrev CNF := List Clause
abbrev Assignment := Nat → Bool

def SAT (f : CNF) : Prop :=
  ∃ a : Assignment, ∀ c ∈ f, ∃ l ∈ c, a l.var = l.positive


structure Compression where
  Input : Type
  Proof : Type
  n : Input → Nat
  size : Proof → Nat
  valid : Input → Proof → Prop
  k : Nat
  label : (f : Input) → (p : Proof) → Fin (size p) → Fin (k * (n f + 1))
  collision : ∀ f p, valid f p → ∀ i j, i ≠ j →
    label f p i = label f p j → ∃ q, valid f q ∧ size q < size p

-- A large certificate cannot have distinct labels at every position.
theorem shorten (S : Compression) (f : S.Input) (p : S.Proof)
    (hp : S.valid f p) (h : S.k * (S.n f + 1) < S.size p) :
    ∃ q, S.valid f q ∧ S.size q < S.size p := by
  classical
  by_contra hn
  have hi : Function.Injective (S.label f p) := by
    intro i j hij
    by_contra hne
    exact hn (S.collision f p hp i j hne hij)
  have hb := Fintype.card_le_of_injective (S.label f p) hi
  simp only [Fintype.card_fin] at hb
  exact (Nat.not_lt_of_ge hb) h

-- Descent gives the global bound from the local collision law.
theorem compress (S : Compression) (f : S.Input) (fuel : Nat) :
    ∀ p, S.valid f p → S.size p ≤ fuel →
      ∃ q, S.valid f q ∧ S.size q ≤ S.k * (S.n f + 1) := by
  induction fuel with
  | zero =>
    intro p hp hs
    exact ⟨p, hp, by omega⟩
  | succ fuel ih =>
    intro p hp hs
    by_cases h : S.size p ≤ S.k * (S.n f + 1)
    · exact ⟨p, hp, h⟩
    · obtain ⟨q, hq, hd⟩ := shorten S f p hp (by omega)
      exact ih q hq (by omega)

theorem linear_certificate (S : Compression) (f : S.Input) (p : S.Proof)
    (hp : S.valid f p) :
    ∃ q, S.valid f q ∧ S.size q ≤ S.k * (S.n f + 1) :=
  compress S f (S.size p) p hp (Nat.le_refl _)

structure Grammar where
  State : Type
  Proof : Type
  root : State
  step : State → State → Prop
  output : State → Option Proof

inductive Reach (G : Grammar) : G.State → Prop where
  | root : Reach G G.root
  | next {s t : G.State} : Reach G s → G.step s t → Reach G t

def Generated (G : Grammar) (p : G.Proof) : Prop :=
  ∃ s, Reach G s ∧ G.output s = some p

-- A finite observation is closed under grammar transitions.
-- This describes an exhaustive trace, not a claim about its construction cost.
structure Observation (G : Grammar) where
  seen : List G.State
  root_seen : G.root ∈ seen
  closed : ∀ s t, s ∈ seen → G.step s t → t ∈ seen
  sound : ∀ s ∈ seen, Reach G s

theorem reachable_seen (G : Grammar) (O : Observation G)
    (s : G.State) (h : Reach G s) : s ∈ O.seen := by
  induction h with
  | root => exact O.root_seen
  | next _ hst ih => exact O.closed _ _ ih hst

def firstOutput (G : Grammar) : List G.State → Option G.Proof
  | [] => none
  | s :: ss => match G.output s with
    | some p => some p
    | none => firstOutput G ss

theorem firstOutput_complete (G : Grammar) (ss : List G.State)
    (s : G.State) (p : G.Proof) (hm : s ∈ ss)
    (ho : G.output s = some p) :
    ∃ q, firstOutput G ss = some q := by
  induction ss with
  | nil => simp at hm
  | cons t ts ih =>
    cases ht : G.output t with
    | some q => exact ⟨q, by simp [firstOutput, ht]⟩
    | none =>
      rcases List.mem_cons.mp hm with he | hm'
      · subst s
        rw [ht] at ho
        cases ho
      · obtain ⟨q, hq⟩ := ih hm'
        exact ⟨q, by simp [firstOutput, ht, hq]⟩

theorem firstOutput_sound (G : Grammar) (ss : List G.State)
    (p : G.Proof) (hp : firstOutput G ss = some p) :
    ∃ s ∈ ss, G.output s = some p := by
  induction ss with
  | nil => simp [firstOutput] at hp
  | cons s ss ih =>
    cases hs : G.output s with
    | some q =>
      have hqp : q = p := by simpa [firstOutput, hs] using hp
      exact ⟨s, (by simp), hs.trans (congrArg some hqp)⟩
    | none =>
      have hp' : firstOutput G ss = some p := by
        simpa [firstOutput, hs] using hp
      obtain ⟨t, ht, hout⟩ := ih hp'
      exact ⟨t, (by simp [ht]), hout⟩

def parse (G : Grammar) (O : Observation G) : Option G.Proof :=
  firstOutput G O.seen

-- Coverage is derived from local transition closure, not assumed separately.
theorem parseCovers (G : Grammar) (O : Observation G) (p : G.Proof)
    (h : Generated G p) : ∃ q, parse G O = some q := by
  obtain ⟨s, hr, ho⟩ := h
  exact firstOutput_complete G O.seen s p (reachable_seen G O s hr) ho

theorem grammar_parser_correct (G : Grammar) (O : Observation G) :
    (∃ p, parse G O = some p) ↔ (∃ p, Generated G p) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨s, hs, ho⟩ := firstOutput_sound G O.seen p hp
    exact ⟨p, s, O.sound s hs, ho⟩
  · rintro ⟨p, hp⟩
    exact parseCovers G O p hp


-- The complete interface. Each field is an explicit mathematical law.
structure Model where
  C : Compression
  decode : C.Input → CNF
  encodeInput : CNF → C.Input
  decode_encode : ∀ f, decode (encodeInput f) = f
  initial : ∀ f, ¬ SAT (decode f) → ∃ p, C.valid f p
  sound : ∀ f p, C.valid f p → ¬ SAT (decode f)
  grammar : C.Input → Grammar
  observation : (f : C.Input) → Observation (grammar f)
  encode : (f : C.Input) → C.Proof → (grammar f).Proof
  generatesShort : ∀ f p, C.valid f p →
    C.size p ≤ C.k * (C.n f + 1) → Generated (grammar f) (encode f p)
  grammarSound : ∀ f q, Generated (grammar f) q → ¬ SAT (decode f)
  clauses : C.Input → Nat
  topoCalls : C.Input → Nat
  dfsCost : C.Input → Nat
  cycleCost : C.Input → Nat
  topoCost : C.Input → Nat
  work : C.Input → Nat
  c : Nat
  clauseBound : ∀ f, clauses f ≤ C.n f + 1
  topoBound : ∀ f, topoCalls f ≤ C.n f + 1
  dfsLinear : ∀ f, dfsCost f ≤ c * (C.n f + 1)
  cycleLinear : ∀ f, cycleCost f ≤ c * (C.n f + 1)
  topoLinear : ∀ f, topoCost f ≤ c * (C.n f + 1)
  accounting : ∀ f, work f ≤ dfsCost f + clauses f * cycleCost f +
    topoCalls f * topoCost f

-- The former abstract predicate is now defined, not assumed.
def Model.satisfiable (M : Model) (f : M.C.Input) : Prop :=
  SAT (M.decode f)

-- A short certificate follows from the local collision law.
theorem unsat_linear (M : Model) (f : M.C.Input) (h : ¬ M.satisfiable f) :
    ∃ p, M.C.valid f p ∧ M.C.size p ≤ M.C.k * (M.C.n f + 1) := by
  obtain ⟨p, hp⟩ := M.initial f h
  exact linear_certificate M.C f p hp

-- A short certificate yields a grammar output, then a parser output.
theorem parser_correct (M : Model) (f : M.C.Input) :
    (∃ p, parse (M.grammar f) (M.observation f) = some p) ↔
      ¬ M.satisfiable f := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (grammar_parser_correct (M.grammar f) (M.observation f)).mp h
    exact M.grammarSound f p hp
  · intro h
    obtain ⟨p, hp, hs⟩ := unsat_linear M f h
    exact parseCovers (M.grammar f) (M.observation f) (M.encode f p)
      (M.generatesShort f p hp hs)

-- The decision procedure depends only on the abstract interface.
def decideSAT (M : Model) (f : M.C.Input) : Bool :=
  match parse (M.grammar f) (M.observation f) with
  | none => true
  | some _ => false

theorem decideSAT_correct (M : Model) (f : M.C.Input) :
    decideSAT M f = true ↔ M.satisfiable f := by
  classical
  cases h : parse (M.grammar f) (M.observation f) with
  | none =>
    have hs : M.satisfiable f := by
      by_contra hn
      obtain ⟨p, hp⟩ := (parser_correct M f).mpr hn
      rw [h] at hp
      cases hp
    simp [decideSAT, h, hs]
  | some p =>
    have hn := (parser_correct M f).mp ⟨p, h⟩
    simp [decideSAT, h, hn]

theorem quadratic (M : Model) (f : M.C.Input) :
    M.work f ≤ 3 * M.c * (M.C.n f + 1)^2 := by
  let t := M.C.n f + 1
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hd : M.dfsCost f ≤ M.c * t := M.dfsLinear f
  have hc : M.clauses f * M.cycleCost f ≤ t * (M.c * t) :=
    Nat.mul_le_mul (M.clauseBound f) (M.cycleLinear f)
  have hs : M.topoCalls f * M.topoCost f ≤ t * (M.c * t) :=
    Nat.mul_le_mul (M.topoBound f) (M.topoLinear f)
  have hdt : M.c * t ≤ t * (M.c * t) := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (M.c * t) ht)
  calc
    M.work f ≤ M.dfsCost f + M.clauses f * M.cycleCost f +
      M.topoCalls f * M.topoCost f := M.accounting f
    _ ≤ M.c * t + t * (M.c * t) + t * (M.c * t) :=
      Nat.add_le_add (Nat.add_le_add hd hc) hs
    _ ≤ t * (M.c * t) + t * (M.c * t) + t * (M.c * t) :=
      Nat.add_le_add (Nat.add_le_add hdt (Nat.le_refl _)) (Nat.le_refl _)
    _ = 3 * M.c * (M.C.n f + 1)^2 := by dsimp [t]; ring

-- The abstract correctness and complexity conclusion.
theorem argument (M : Model) (f : M.C.Input) :
    (decideSAT M f = true ↔ M.satisfiable f) ∧
      M.work f ≤ 3 * M.c * (M.C.n f + 1)^2 :=
  ⟨decideSAT_correct M f, quadratic M f⟩

-- Transfer the result to every standard CNF formula.
def decideCNF (M : Model) (f : CNF) : Bool :=
  decideSAT M (M.encodeInput f)

theorem argument_CNF (M : Model) (f : CNF) :
    (decideCNF M f = true ↔ SAT f) ∧
      M.work (M.encodeInput f) ≤ 3 * M.c * (M.C.n (M.encodeInput f) + 1)^2 := by
  simpa only [decideCNF, Model.satisfiable, M.decode_encode] using
    (argument M (M.encodeInput f))

#print axioms argument_CNF
#print axioms shorten
#print axioms compress
#print axioms linear_certificate
#print axioms reachable_seen
#print axioms parseCovers
#print axioms grammar_parser_correct
#print axioms unsat_linear
#print axioms parser_correct
#print axioms decideSAT_correct
#print axioms quadratic
#print axioms argument

end LightAbstractSAT
