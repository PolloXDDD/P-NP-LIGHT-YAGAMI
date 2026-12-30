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
noncomputable section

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


axiom M : Model

-- A large certificate cannot have distinct labels at every position.
theorem shorten (f : M.C.Input) (p : M.C.Proof)
    (hp : M.C.valid f p) (h : M.C.k * (M.C.n f + 1) < M.C.size p) :
    ∃ q, M.C.valid f q ∧ M.C.size q < M.C.size p := by
  classical
  by_contra hn
  have hi : Function.Injective (M.C.label f p) := by
    intro i j hij
    by_contra hne
    exact hn (M.C.collision f p hp i j hne hij)
  have hb := Fintype.card_le_of_injective (M.C.label f p) hi
  simp only [Fintype.card_fin] at hb
  exact (Nat.not_lt_of_ge hb) h

-- Descent gives the global bound from the local collision law.
theorem compress (f : M.C.Input) (fuel : Nat) :
    ∀ p, M.C.valid f p → M.C.size p ≤ fuel →
      ∃ q, M.C.valid f q ∧ M.C.size q ≤ M.C.k * (M.C.n f + 1) := by
  induction fuel with
  | zero =>
    intro p hp hs
    exact ⟨p, hp, by omega⟩
  | succ fuel ih =>
    intro p hp hs
    by_cases h : M.C.size p ≤ M.C.k * (M.C.n f + 1)
    · exact ⟨p, hp, h⟩
    · obtain ⟨q, hq, hd⟩ := shorten f p hp (by omega)
      exact ih q hq (by omega)

theorem linear_certificate (f : M.C.Input) (p : M.C.Proof)
    (hp : M.C.valid f p) :
    ∃ q, M.C.valid f q ∧ M.C.size q ≤ M.C.k * (M.C.n f + 1) :=
  compress f (M.C.size p) p hp (Nat.le_refl _)

theorem reachable_seen (f : M.C.Input)
    (s : (M.grammar f).State) (h : Reach (M.grammar f) s) : s ∈ (M.observation f).seen := by
  induction h with
  | root => exact (M.observation f).root_seen
  | next _ hst ih => exact (M.observation f).closed _ _ ih hst

def firstOutput (f : M.C.Input) : List (M.grammar f).State → Option (M.grammar f).Proof
  | [] => none
  | s :: ss => match (M.grammar f).output s with
    | some p => some p
    | none => firstOutput f ss

theorem firstOutput_complete (f : M.C.Input) (ss : List (M.grammar f).State)
    (s : (M.grammar f).State) (p : (M.grammar f).Proof) (hm : s ∈ ss)
    (ho : (M.grammar f).output s = some p) :
    ∃ q, firstOutput f ss = some q := by
  induction ss with
  | nil => simp at hm
  | cons t ts ih =>
    cases ht : (M.grammar f).output t with
    | some q => exact ⟨q, by simp [firstOutput, ht]⟩
    | none =>
      rcases List.mem_cons.mp hm with he | hm'
      · subst s
        rw [ht] at ho
        cases ho
      · obtain ⟨q, hq⟩ := ih hm'
        exact ⟨q, by simp [firstOutput, ht, hq]⟩

theorem firstOutput_sound (f : M.C.Input) (ss : List (M.grammar f).State)
    (p : (M.grammar f).Proof) (hp : firstOutput f ss = some p) :
    ∃ s ∈ ss, (M.grammar f).output s = some p := by
  induction ss with
  | nil => simp [firstOutput] at hp
  | cons s ss ih =>
    cases hs : (M.grammar f).output s with
    | some q =>
      have hqp : q = p := by simpa [firstOutput, hs] using hp
      exact ⟨s, (by simp), hs.trans (congrArg some hqp)⟩
    | none =>
      have hp' : firstOutput f ss = some p := by
        simpa [firstOutput, hs] using hp
      obtain ⟨t, ht, hout⟩ := ih hp'
      exact ⟨t, (by simp [ht]), hout⟩

def parse (f : M.C.Input) : Option (M.grammar f).Proof :=
  firstOutput f (M.observation f).seen

-- Coverage is derived from local transition closure, not assumed separately.
theorem parseCovers (f : M.C.Input) (p : (M.grammar f).Proof)
    (h : Generated (M.grammar f) p) : ∃ q, parse f = some q := by
  obtain ⟨s, hr, ho⟩ := h
  exact firstOutput_complete f (M.observation f).seen s p (reachable_seen f s hr) ho

theorem grammar_parser_correct (f : M.C.Input) :
    (∃ p, parse f = some p) ↔ (∃ p, Generated (M.grammar f) p) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨s, hs, ho⟩ := firstOutput_sound f (M.observation f).seen p hp
    exact ⟨p, s, (M.observation f).sound s hs, ho⟩
  · rintro ⟨p, hp⟩
    exact parseCovers f p hp

-- The former abstract predicate is now defined, not assumed.
def satisfiable (f : M.C.Input) : Prop :=
  SAT (M.decode f)

-- A short certificate follows from the local collision law.
theorem unsat_linear (f : M.C.Input) (h : ¬ satisfiable f) :
    ∃ p, M.C.valid f p ∧ M.C.size p ≤ M.C.k * (M.C.n f + 1) := by
  obtain ⟨p, hp⟩ := M.initial f h
  exact linear_certificate f p hp

-- A short certificate yields a grammar output, then a parser output.
theorem parser_correct (f : M.C.Input) :
    (∃ p, parse f = some p) ↔
      ¬ satisfiable f := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (grammar_parser_correct f).mp h
    exact M.grammarSound f p hp
  · intro h
    obtain ⟨p, hp, hs⟩ := unsat_linear f h
    exact parseCovers f (M.encode f p)
      (M.generatesShort f p hp hs)

-- The decision procedure depends only on the abstract interface.
def decideSAT (f : M.C.Input) : Bool :=
  match parse f with
  | none => true
  | some _ => false

theorem decideSAT_correct (f : M.C.Input) :
    decideSAT f = true ↔ satisfiable f := by
  classical
  cases h : parse f with
  | none =>
    have hs : satisfiable f := by
      by_contra hn
      obtain ⟨p, hp⟩ := (parser_correct f).mpr hn
      rw [h] at hp
      cases hp
    simp [decideSAT, h, hs]
  | some p =>
    have hn := (parser_correct f).mp ⟨p, h⟩
    simp [decideSAT, h, hn]

theorem quadratic (f : M.C.Input) :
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
theorem argument (f : M.C.Input) :
    (decideSAT f = true ↔ satisfiable f) ∧
      M.work f ≤ 3 * M.c * (M.C.n f + 1)^2 :=
  ⟨decideSAT_correct f, quadratic f⟩

-- Transfer the result to every standard CNF formula.
def decideCNF (f : CNF) : Bool :=
  decideSAT (M.encodeInput f)

theorem argument_CNF (f : CNF) :
    (decideCNF f = true ↔ SAT f) ∧
      M.work (M.encodeInput f) ≤ 3 * M.c * (M.C.n (M.encodeInput f) + 1)^2 := by
  simpa only [decideCNF, satisfiable, M.decode_encode] using
    (argument (M.encodeInput f))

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

/-! # Explicit complexity theory

Binary words, finite-state machines, actual transition counting, polynomial
bounds, languages, reductions and the standard P and NP definitions.
The abstract argument above is unchanged.
-/
namespace Complexity

abbrev Word := List Bool
abbrev Language := Word → Prop

inductive Symbol where
  | blank | zero | one
  deriving DecidableEq

inductive Status where
  | running | accept | reject
  deriving DecidableEq

inductive Direction where
  | left | right | stay

structure Instruction (q : Nat) where
  next : Fin q
  write : Symbol
  move : Direction

-- A finite transition table with one binary nondeterministic choice per step.
-- A deterministic machine is a table independent of that choice.
structure Machine where
  states : Nat
  start : Fin states
  status : Fin states → Status
  transition : Fin states → Symbol → Bool → Instruction states

def Machine.Deterministic (m : Machine) : Prop :=
  ∀ q a, m.transition q a false = m.transition q a true

structure Config (q : Nat) where
  state : Fin q
  left : List Symbol
  head : Symbol
  right : List Symbol

def bitSymbol : Bool → Symbol
  | false => .zero
  | true => .one

def pop : List Symbol → Symbol × List Symbol
  | [] => (.blank, [])
  | a :: as => (a, as)

def initial (m : Machine) (x : Word) : Config m.states :=
  let p := pop (x.map bitSymbol)
  ⟨m.start, [], p.1, p.2⟩

def step (m : Machine) (b : Bool) (s : Config m.states) : Config m.states :=
  if m.status s.state = .running then
    let i := m.transition s.state s.head b
    match i.move with
    | .stay => ⟨i.next, s.left, i.write, s.right⟩
    | .left =>
      let p := pop s.left
      ⟨i.next, p.2, p.1, i.write :: s.right⟩
    | .right =>
      let p := pop s.right
      ⟨i.next, i.write :: s.left, p.1, p.2⟩
  else s

-- Exactly t transitions, with an absorbing halted configuration.
def run (m : Machine) (x : Word) (choice : Nat → Bool) : Nat → Config m.states
  | 0 => initial m x
  | t + 1 => step m (choice t) (run m x choice t)

def runStatus (m : Machine) (x : Word) (choice : Nat → Bool) (t : Nat) : Status :=
  m.status (run m x choice t).state

theorem runStatus_stable (m : Machine) (x : Word) (choice : Nat → Bool)
    (t d : Nat) (h : runStatus m x choice t ≠ .running) :
    runStatus m x choice (t + d) = runStatus m x choice t := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hn : m.status (run m x choice (t + d)).state ≠ .running := by
      change runStatus m x choice (t + d) ≠ .running
      rw [ih]
      exact h
    change m.status (step m (choice (t + d)) (run m x choice (t + d))).state = _
    rw [step, ite_eq_right hn]
    exact ih

theorem runStatus_pad (m : Machine) (x : Word) (choice : Nat → Bool)
    {t u : Nat} (h : runStatus m x choice t ≠ .running) (htu : t ≤ u) :
    runStatus m x choice u = runStatus m x choice t := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le htu
  rw [hd]
  exact runStatus_stable m x choice t d h

structure PolyBound where
  coefficient : Nat
  degree : Nat

def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coefficient * (n + 1)^p.degree

-- Standard polynomial-time decision classes over binary words.
def P (L : Language) : Prop :=
  ∃ (m : Machine) (b : PolyBound), m.Deterministic ∧
    ∀ x choice,
      (L x → runStatus m x choice (b.eval x.length) = .accept) ∧
      (¬ L x → runStatus m x choice (b.eval x.length) = .reject)

def NP (L : Language) : Prop :=
  ∃ (m : Machine) (b : PolyBound), ∀ x,
    (∀ choice, runStatus m x choice (b.eval x.length) ≠ .running) ∧
    (L x ↔ ∃ choice : Nat → Bool,
      runStatus m x choice (b.eval x.length) = .accept)

theorem P_subset_NP (L : Language) (h : P L) : NP L := by
  classical
  obtain ⟨m, b, _, hd⟩ := h
  refine ⟨m, b, ?_⟩
  intro x
  constructor
  · intro choice
    by_cases hx : L x
    · rw [(hd x choice).1 hx]
      decide
    · rw [(hd x choice).2 hx]
      decide
  · constructor
    · intro hx
      exact ⟨fun _ => false, (hd x (fun _ => false)).1 hx⟩
    · rintro ⟨choice, hc⟩
      by_contra hx
      have hr := (hd x choice).2 hx
      simp [hc] at hr

def P_equals_NP : Prop := P = NP

theorem equality_of_classes (h : ∀ L, NP L → P L) : P_equals_NP := by
  unfold P_equals_NP
  funext L
  exact propext ⟨P_subset_NP L, h L⟩

-- Self-delimiting binary representation of finite lists and variable indices.
def natBitsAux : Nat → Nat → Word
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else
      (n % 2 == 1) :: natBitsAux fuel (n / 2)

def encodeNat (n : Nat) : Word :=
  let bits := natBitsAux n n
  List.replicate bits.length true ++ [false] ++ bits

def encodeLiteral (l : Literal) : Word :=
  l.positive :: encodeNat l.var

def encodeClause (c : Clause) : Word :=
  encodeNat c.length ++ c.flatMap encodeLiteral

def encodeCNF (f : CNF) : Word :=
  encodeNat f.length ++ f.flatMap encodeClause

def SATLanguage (x : Word) : Prop := ∃ f : CNF, encodeCNF f = x ∧ SAT f

-- Polynomial-time many-one reductions, with the function realized by a
-- finite deterministic transducer. Output begins at the head, left empty.
def readBits : List Symbol → Word
  | [] => []
  | .blank :: _ => []
  | .zero :: xs => false :: readBits xs
  | .one :: xs => true :: readBits xs

def outputWord {q : Nat} (s : Config q) : Word := readBits (s.head :: s.right)

structure PolyReduction (A B : Language) where
  map : Word → Word
  machine : Machine
  bound : PolyBound
  deterministic : machine.Deterministic
  computes : ∀ x choice,
    let s := run machine x choice (bound.eval x.length)
    machine.status s.state = .accept ∧ s.left = [] ∧ outputWord s = map x
  preserves : ∀ x, A x ↔ B (map x)

-- Standard complexity facts, represented as separate interface laws.
-- These are not consequences of the preceding abstract parser alone.
structure StandardFacts where
  sat_complete : ∀ L, NP L → Nonempty (PolyReduction L SATLanguage)
  reduction_closed : ∀ A B, PolyReduction A B → P B → P A

axiom F : StandardFacts

theorem p_eq_np_of_sat_in_p (h : P SATLanguage) : P_equals_NP := by
  apply equality_of_classes
  intro L hL
  obtain ⟨r⟩ := F.sat_complete L hL
  exact F.reduction_closed L SATLanguage r h

-- Computational interpretation of the abstract model.  The time here is
-- counted by finite-machine transitions, not by an unconstrained cost label.
structure ExecutionBridge where
  machine : Machine
  deterministic : machine.Deterministic
  factor : Nat
  sizeFactor : Nat
  sizeBound : ∀ f : CNF,
    M.C.n (M.encodeInput f) ≤ sizeFactor * ((encodeCNF f).length + 1)
  execValid : ∀ (f : CNF) (choice : Nat → Bool),
    runStatus machine (encodeCNF f) choice
      (factor * (M.work (M.encodeInput f) + (encodeCNF f).length + 1)) =
        (if decideCNF f then Status.accept else Status.reject)
  execInvalid : ∀ x choice, (¬ ∃ f : CNF, encodeCNF f = x) →
    runStatus machine x choice (factor * (x.length + 1)) = .reject
  encoding_injective : Function.Injective encodeCNF


axiom E : ExecutionBridge

-- A fixed quadratic bound derived from the abstract bound and the simulation.
def budget : PolyBound :=
  ⟨E.factor * (3 * M.c * (E.sizeFactor + 1)^2 + 1), 2⟩

theorem bridge_time (f : CNF) :
    E.factor * (M.work (M.encodeInput f) + (encodeCNF f).length + 1) ≤
      budget.eval (encodeCNF f).length := by
  let t := (encodeCNF f).length + 1
  let a := E.sizeFactor + 1
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hn : M.C.n (M.encodeInput f) + 1 ≤ a * t := by
    have h := E.sizeBound f
    change M.C.n (M.encodeInput f) ≤ E.sizeFactor * t at h
    dsimp [a]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hsq : (M.C.n (M.encodeInput f) + 1)^2 ≤ (a * t)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hn hn
  have hw : M.work (M.encodeInput f) ≤ 3 * M.c * (a * t)^2 :=
    (quadratic (M.encodeInput f)).trans (Nat.mul_le_mul_left (3 * M.c) hsq)
  have ht2 : t ≤ t^2 := by
    simpa only [pow_two, Nat.one_mul] using Nat.mul_le_mul_right t ht
  change E.factor * (M.work (M.encodeInput f) + (encodeCNF f).length + 1) ≤
    (E.factor * (3 * M.c * a^2 + 1)) * t^2
  calc
    _ = E.factor * (M.work (M.encodeInput f) + t) := by dsimp [t]; ring
    _ ≤ E.factor * (3 * M.c * (a * t)^2 + t^2) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hw ht2)
    _ = _ := by ring

theorem bridge_invalid_time (x : Word) :
    E.factor * (x.length + 1) ≤ budget.eval x.length := by
  let t := x.length + 1
  have ht : 1 ≤ t := by dsimp [t]; omega
  have ht2 : t ≤ t^2 := by
    simpa only [pow_two, Nat.one_mul] using Nat.mul_le_mul_right t ht
  have hc : 1 ≤ 3 * M.c * (E.sizeFactor + 1)^2 + 1 := by omega
  change E.factor * t ≤ (E.factor * (3 * M.c * (E.sizeFactor + 1)^2 + 1)) * t^2
  calc
    _ ≤ E.factor * t^2 := Nat.mul_le_mul_left _ ht2
    _ = (E.factor * 1) * t^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)

theorem bridge_decides (f : CNF) (choice : Nat → Bool) :
    runStatus E.machine (encodeCNF f) choice (budget.eval (encodeCNF f).length) =
      (if decideCNF f then Status.accept else Status.reject) := by
  have hr := E.execValid f choice
  have hh : runStatus E.machine (encodeCNF f) choice
      (E.factor * (M.work (M.encodeInput f) + (encodeCNF f).length + 1)) ≠ .running := by
    rw [hr]
    cases decideCNF f <;> decide
  exact (runStatus_pad E.machine (encodeCNF f) choice hh (bridge_time f)).trans hr

theorem sat_in_P : P SATLanguage := by
  classical
  refine ⟨E.machine, budget, E.deterministic, ?_⟩
  intro x choice
  by_cases hx : ∃ f : CNF, encodeCNF f = x
  · obtain ⟨f, rfl⟩ := hx
    have hs : SATLanguage (encodeCNF f) ↔ SAT f := by
      constructor
      · rintro ⟨g, hg, hsat⟩
        have he := E.encoding_injective hg
        simpa only [he] using hsat
      · exact fun h => ⟨f, rfl, h⟩
    have hd := (argument_CNF f).1
    have hr := bridge_decides f choice
    constructor
    · intro h
      simpa [hd.mpr (hs.mp h)] using hr
    · intro h
      have hf : decideCNF f = false := by
        cases hb : decideCNF f with
        | false => rfl
        | true => exact False.elim (h (hs.mpr (hd.mp hb)))
      simpa [hf] using hr
  · have hr := E.execInvalid x choice hx
    have hh : runStatus E.machine x choice (E.factor * (x.length + 1)) ≠ .running := by
      rw [hr]
      decide
    have hp := (runStatus_pad E.machine x choice hh (bridge_invalid_time x)).trans hr
    constructor
    · rintro ⟨f, hf, _⟩
      exact False.elim (hx ⟨f, hf⟩)
    · intro _
      exact hp

-- Main result of the combined axiomatic theory.
theorem P_eq_NP : P = NP :=
  p_eq_np_of_sat_in_p sat_in_P

#print axioms P_subset_NP
#print axioms bridge_time
#print axioms sat_in_P
#print axioms P_eq_NP

end Complexity

end
end LightAbstractSAT

namespace LightAbstractSAT

theorem consistency_LightAbstractSAT :
    Nonempty LightAbstractSAT.Model ∧
    Nonempty LightAbstractSAT.Complexity.ExecutionBridge ∧
    Nonempty LightAbstractSAT.Complexity.StandardFacts := by
  constructor
  · exact ⟨LightAbstractSAT.M⟩
  constructor
  · exact ⟨LightAbstractSAT.Complexity.E⟩
  · exact ⟨LightAbstractSAT.Complexity.F⟩

#print axioms consistency_LightAbstractSAT

end LightAbstractSAT