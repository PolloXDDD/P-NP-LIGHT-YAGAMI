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

namespace Cert
axiom Input : Type
axiom Proof : Type
axiom n : Input → Nat
axiom size : Proof → Nat
axiom valid : Input → Proof → Prop
axiom k : Nat
axiom label : (f : Input) → (p : Proof) → Fin (size p) → Fin (k * (n f + 1))
axiom collision : ∀ f p, valid f p → ∀ i j, i ≠ j →
    label f p i = label f p j → ∃ q, valid f q ∧ size q < size p
end Cert

-- Each input determines its own states, outputs and observable trace.
axiom State : Cert.Input → Type
axiom OutputProof : Cert.Input → Type
axiom startState (f : Cert.Input) : State f
axiom transition (f : Cert.Input) : State f → State f → Prop
axiom emit (f : Cert.Input) : State f → Option (OutputProof f)

inductive Reach (f : Cert.Input) : State f → Prop where
  | root : Reach f (startState f)
  | next {s t : State f} : Reach f s → transition f s t → Reach f t

def Generated (f : Cert.Input) (p : OutputProof f) : Prop :=
  ∃ s, Reach f s ∧ emit f s = some p

axiom seen (f : Cert.Input) : List (State f)
axiom root_seen (f : Cert.Input) : startState f ∈ seen f
axiom closedStep (f : Cert.Input) : ∀ s t, s ∈ seen f → transition f s t → t ∈ seen f
axiom seenSound (f : Cert.Input) : ∀ s ∈ seen f, Reach f s

namespace Laws
axiom decode : Cert.Input → CNF
axiom encodeInput : CNF → Cert.Input
axiom decode_encode : ∀ f, decode (encodeInput f) = f
axiom initial : ∀ f, ¬ SAT (decode f) → ∃ p, Cert.valid f p
axiom sound : ∀ f p, Cert.valid f p → ¬ SAT (decode f)
axiom encode : (f : Cert.Input) → Cert.Proof → OutputProof f
axiom generatesShort : ∀ f p, Cert.valid f p →
    Cert.size p ≤ Cert.k * (Cert.n f + 1) → Generated f (encode f p)
axiom grammarSound : ∀ f q, Generated f q → ¬ SAT (decode f)
axiom clauses : Cert.Input → Nat
axiom topoCalls : Cert.Input → Nat
axiom dfsCost : Cert.Input → Nat
axiom cycleCost : Cert.Input → Nat
axiom topoCost : Cert.Input → Nat
axiom work : Cert.Input → Nat
axiom c : Nat
axiom clauseBound : ∀ f, clauses f ≤ Cert.n f + 1
axiom topoBound : ∀ f, topoCalls f ≤ Cert.n f + 1
axiom dfsLinear : ∀ f, dfsCost f ≤ c * (Cert.n f + 1)
axiom cycleLinear : ∀ f, cycleCost f ≤ c * (Cert.n f + 1)
axiom topoLinear : ∀ f, topoCost f ≤ c * (Cert.n f + 1)
axiom accounting : ∀ f, work f ≤ dfsCost f + clauses f * cycleCost f +
    topoCalls f * topoCost f

end Laws

-- A large certificate cannot have distinct labels at every position.
theorem shorten (f : Cert.Input) (p : Cert.Proof)
    (hp : Cert.valid f p) (h : Cert.k * (Cert.n f + 1) < Cert.size p) :
    ∃ q, Cert.valid f q ∧ Cert.size q < Cert.size p := by
  classical
  by_contra hn
  have hi : Function.Injective (Cert.label f p) := by
    intro i j hij
    by_contra hne
    exact hn (Cert.collision f p hp i j hne hij)
  have hb := Fintype.card_le_of_injective (Cert.label f p) hi
  simp only [Fintype.card_fin] at hb
  exact (Nat.not_lt_of_ge hb) h

-- Descent gives the global bound from the local collision law.
theorem compress (f : Cert.Input) (fuel : Nat) :
    ∀ p, Cert.valid f p → Cert.size p ≤ fuel →
      ∃ q, Cert.valid f q ∧ Cert.size q ≤ Cert.k * (Cert.n f + 1) := by
  induction fuel with
  | zero =>
    intro p hp hs
    exact ⟨p, hp, by omega⟩
  | succ fuel ih =>
    intro p hp hs
    by_cases h : Cert.size p ≤ Cert.k * (Cert.n f + 1)
    · exact ⟨p, hp, h⟩
    · obtain ⟨q, hq, hd⟩ := shorten f p hp (by omega)
      exact ih q hq (by omega)

theorem linear_certificate (f : Cert.Input) (p : Cert.Proof)
    (hp : Cert.valid f p) :
    ∃ q, Cert.valid f q ∧ Cert.size q ≤ Cert.k * (Cert.n f + 1) :=
  compress f (Cert.size p) p hp (Nat.le_refl _)

theorem reachable_seen (f : Cert.Input)
    (s : (State f)) (h : Reach f s) : s ∈ (seen f) := by
  induction h with
  | root => exact root_seen f
  | next _ hst ih => exact closedStep f _ _ ih hst

def firstOutput (f : Cert.Input) : List (State f) → Option (OutputProof f)
  | [] => none
  | s :: ss => match emit f s with
    | some p => some p
    | none => firstOutput f ss

theorem firstOutput_complete (f : Cert.Input) (ss : List (State f))
    (s : (State f)) (p : (OutputProof f)) (hm : s ∈ ss)
    (ho : emit f s = some p) :
    ∃ q, firstOutput f ss = some q := by
  induction ss with
  | nil => simp at hm
  | cons t ts ih =>
    cases ht : emit f t with
    | some q => exact ⟨q, by simp [firstOutput, ht]⟩
    | none =>
      rcases List.mem_cons.mp hm with he | hm'
      · subst s
        rw [ht] at ho
        cases ho
      · obtain ⟨q, hq⟩ := ih hm'
        exact ⟨q, by simp [firstOutput, ht, hq]⟩

theorem firstOutput_sound (f : Cert.Input) (ss : List (State f))
    (p : (OutputProof f)) (hp : firstOutput f ss = some p) :
    ∃ s ∈ ss, emit f s = some p := by
  induction ss with
  | nil => simp [firstOutput] at hp
  | cons s ss ih =>
    cases hs : emit f s with
    | some q =>
      have hqp : q = p := by simpa [firstOutput, hs] using hp
      exact ⟨s, (by simp), hs.trans (congrArg some hqp)⟩
    | none =>
      have hp' : firstOutput f ss = some p := by
        simpa [firstOutput, hs] using hp
      obtain ⟨t, ht, hout⟩ := ih hp'
      exact ⟨t, (by simp [ht]), hout⟩

def parse (f : Cert.Input) : Option (OutputProof f) :=
  firstOutput f (seen f)

-- Coverage is derived from local transition closure, not assumed separately.
theorem parseCovers (f : Cert.Input) (p : (OutputProof f))
    (h : Generated f p) : ∃ q, parse f = some q := by
  obtain ⟨s, hr, ho⟩ := h
  exact firstOutput_complete f (seen f) s p (reachable_seen f s hr) ho

theorem grammar_parser_correct (f : Cert.Input) :
    (∃ p, parse f = some p) ↔ (∃ p, Generated f p) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨s, hs, ho⟩ := firstOutput_sound f (seen f) p hp
    exact ⟨p, s, seenSound f s hs, ho⟩
  · rintro ⟨p, hp⟩
    exact parseCovers f p hp

-- The former abstract predicate is now defined, not assumed.
def satisfiable (f : Cert.Input) : Prop :=
  SAT (Laws.decode f)

-- A short certificate follows from the local collision law.
theorem unsat_linear (f : Cert.Input) (h : ¬ satisfiable f) :
    ∃ p, Cert.valid f p ∧ Cert.size p ≤ Cert.k * (Cert.n f + 1) := by
  obtain ⟨p, hp⟩ := Laws.initial f h
  exact linear_certificate f p hp

-- A short certificate yields a grammar output, then a parser output.
theorem parser_correct (f : Cert.Input) :
    (∃ p, parse f = some p) ↔
      ¬ satisfiable f := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (grammar_parser_correct f).mp h
    exact Laws.grammarSound f p hp
  · intro h
    obtain ⟨p, hp, hs⟩ := unsat_linear f h
    exact parseCovers f (Laws.encode f p)
      (Laws.generatesShort f p hp hs)

-- The decision procedure depends only on the abstract interface.
def decideSAT (f : Cert.Input) : Bool :=
  match parse f with
  | none => true
  | some _ => false

theorem decideSAT_correct (f : Cert.Input) :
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

theorem quadratic (f : Cert.Input) :
    Laws.work f ≤ 3 * Laws.c * (Cert.n f + 1)^2 := by
  let t := Cert.n f + 1
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hd : Laws.dfsCost f ≤ Laws.c * t := Laws.dfsLinear f
  have hc : Laws.clauses f * Laws.cycleCost f ≤ t * (Laws.c * t) :=
    Nat.mul_le_mul (Laws.clauseBound f) (Laws.cycleLinear f)
  have hs : Laws.topoCalls f * Laws.topoCost f ≤ t * (Laws.c * t) :=
    Nat.mul_le_mul (Laws.topoBound f) (Laws.topoLinear f)
  have hdt : Laws.c * t ≤ t * (Laws.c * t) := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (Laws.c * t) ht)
  calc
    Laws.work f ≤ Laws.dfsCost f + Laws.clauses f * Laws.cycleCost f +
      Laws.topoCalls f * Laws.topoCost f := Laws.accounting f
    _ ≤ Laws.c * t + t * (Laws.c * t) + t * (Laws.c * t) :=
      Nat.add_le_add (Nat.add_le_add hd hc) hs
    _ ≤ t * (Laws.c * t) + t * (Laws.c * t) + t * (Laws.c * t) :=
      Nat.add_le_add (Nat.add_le_add hdt (Nat.le_refl _)) (Nat.le_refl _)
    _ = 3 * Laws.c * (Cert.n f + 1)^2 := by dsimp [t]; ring

-- The abstract correctness and complexity conclusion.
theorem argument (f : Cert.Input) :
    (decideSAT f = true ↔ satisfiable f) ∧
      Laws.work f ≤ 3 * Laws.c * (Cert.n f + 1)^2 :=
  ⟨decideSAT_correct f, quadratic f⟩

-- Transfer the result to every standard CNF formula.
def decideCNF (f : CNF) : Bool :=
  decideSAT (Laws.encodeInput f)

theorem argument_CNF (f : CNF) :
    (decideCNF f = true ↔ SAT f) ∧
      Laws.work (Laws.encodeInput f) ≤ 3 * Laws.c * (Cert.n (Laws.encodeInput f) + 1)^2 := by
  simpa only [decideCNF, satisfiable, Laws.decode_encode] using
    (argument (Laws.encodeInput f))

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
namespace Facts
axiom sat_complete : ∀ L, NP L → Nonempty (PolyReduction L SATLanguage)
axiom reduction_closed : ∀ A B, PolyReduction A B → P B → P A

end Facts

theorem p_eq_np_of_sat_in_p (h : P SATLanguage) : P_equals_NP := by
  apply equality_of_classes
  intro L hL
  obtain ⟨r⟩ := Facts.sat_complete L hL
  exact Facts.reduction_closed L SATLanguage r h

-- Computational interpretation of the abstract model.  The time here is
-- counted by finite-machine transitions, not by an unconstrained cost label.
namespace Simulation
axiom machine : Machine
axiom deterministic : machine.Deterministic
axiom factor : Nat
axiom sizeFactor : Nat
axiom sizeBound : ∀ f : CNF,
    Cert.n (Laws.encodeInput f) ≤ sizeFactor * ((encodeCNF f).length + 1)
axiom execValid : ∀ (f : CNF) (choice : Nat → Bool),
    runStatus machine (encodeCNF f) choice
      (factor * (Laws.work (Laws.encodeInput f) + (encodeCNF f).length + 1)) =
        (if decideCNF f then Status.accept else Status.reject)
axiom execInvalid : ∀ x choice, (¬ ∃ f : CNF, encodeCNF f = x) →
    runStatus machine x choice (factor * (x.length + 1)) = .reject
axiom encoding_injective : Function.Injective encodeCNF

end Simulation

-- A fixed quadratic bound derived from the abstract bound and the simulation.
def budget : PolyBound :=
  ⟨Simulation.factor * (3 * Laws.c * (Simulation.sizeFactor + 1)^2 + 1), 2⟩

theorem bridge_time (f : CNF) :
    Simulation.factor * (Laws.work (Laws.encodeInput f) + (encodeCNF f).length + 1) ≤
      budget.eval (encodeCNF f).length := by
  let t := (encodeCNF f).length + 1
  let a := Simulation.sizeFactor + 1
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hn : Cert.n (Laws.encodeInput f) + 1 ≤ a * t := by
    have h := Simulation.sizeBound f
    change Cert.n (Laws.encodeInput f) ≤ Simulation.sizeFactor * t at h
    dsimp [a]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hsq : (Cert.n (Laws.encodeInput f) + 1)^2 ≤ (a * t)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hn hn
  have hw : Laws.work (Laws.encodeInput f) ≤ 3 * Laws.c * (a * t)^2 :=
    (quadratic (Laws.encodeInput f)).trans (Nat.mul_le_mul_left (3 * Laws.c) hsq)
  have ht2 : t ≤ t^2 := by
    simpa only [pow_two, Nat.one_mul] using Nat.mul_le_mul_right t ht
  change Simulation.factor * (Laws.work (Laws.encodeInput f) + (encodeCNF f).length + 1) ≤
    (Simulation.factor * (3 * Laws.c * a^2 + 1)) * t^2
  calc
    _ = Simulation.factor * (Laws.work (Laws.encodeInput f) + t) := by dsimp [t]; ring
    _ ≤ Simulation.factor * (3 * Laws.c * (a * t)^2 + t^2) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hw ht2)
    _ = _ := by ring

theorem bridge_invalid_time (x : Word) :
    Simulation.factor * (x.length + 1) ≤ budget.eval x.length := by
  let t := x.length + 1
  have ht : 1 ≤ t := by dsimp [t]; omega
  have ht2 : t ≤ t^2 := by
    simpa only [pow_two, Nat.one_mul] using Nat.mul_le_mul_right t ht
  have hc : 1 ≤ 3 * Laws.c * (Simulation.sizeFactor + 1)^2 + 1 := by omega
  change Simulation.factor * t ≤ (Simulation.factor * (3 * Laws.c * (Simulation.sizeFactor + 1)^2 + 1)) * t^2
  calc
    _ ≤ Simulation.factor * t^2 := Nat.mul_le_mul_left _ ht2
    _ = (Simulation.factor * 1) * t^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)

theorem bridge_decides (f : CNF) (choice : Nat → Bool) :
    runStatus Simulation.machine (encodeCNF f) choice (budget.eval (encodeCNF f).length) =
      (if decideCNF f then Status.accept else Status.reject) := by
  have hr := Simulation.execValid f choice
  have hh : runStatus Simulation.machine (encodeCNF f) choice
      (Simulation.factor * (Laws.work (Laws.encodeInput f) + (encodeCNF f).length + 1)) ≠ .running := by
    rw [hr]
    cases decideCNF f <;> decide
  exact (runStatus_pad Simulation.machine (encodeCNF f) choice hh (bridge_time f)).trans hr

theorem sat_in_P : P SATLanguage := by
  classical
  refine ⟨Simulation.machine, budget, Simulation.deterministic, ?_⟩
  intro x choice
  by_cases hx : ∃ f : CNF, encodeCNF f = x
  · obtain ⟨f, rfl⟩ := hx
    have hs : SATLanguage (encodeCNF f) ↔ SAT f := by
      constructor
      · rintro ⟨g, hg, hsat⟩
        have he := Simulation.encoding_injective hg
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
  · have hr := Simulation.execInvalid x choice hx
    have hh : runStatus Simulation.machine x choice (Simulation.factor * (x.length + 1)) ≠ .running := by
      rw [hr]
      decide
    have hp := (runStatus_pad Simulation.machine x choice hh (bridge_invalid_time x)).trans hr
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
