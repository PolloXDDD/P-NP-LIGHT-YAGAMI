import Init

/-!
# Axiomatization of the proposed graph parser
The internal representations and operations are deliberately unspecified.
Axioms are local assumptions about a model, not established theorems.
-/
namespace LightAxiomatization

inductive Steps {A : Type} (R : A → A → Prop) : A → A → Prop where
  | refl (a : A) : Steps R a a
  | tail {a b c : A} : Steps R a b → R b c → Steps R a c

structure Signature where
  CNF33 : Type
  Graph : Type
  ProofTree : Type
  Production : Type
  DAG : Type
  Order : Type
  DFSResult : Type
  CycleResult : Type
  inputSize : CNF33 → Nat
  clauseCount : CNF33 → Nat
  proofSize : ProofTree → Nat
  dagSize : DAG → Nat
  unsat : CNF33 → Prop
  resolution : CNF33 → ProofTree → Prop
  extendedResolution : CNF33 → ProofTree → Prop
  compressStep : ProofTree → ProofTree → Prop
  graph : CNF33 → Graph
  dfs : Graph → DFSResult
  findCycle : (f : CNF33) → Fin (clauseCount f) → CycleResult
  initial : Production
  UNSAT : Production
  ruleCount : Nat
  ruleKind : Production → Fin ruleCount
  generated : CNF33 → ProofTree → Prop
  contextAllows : Production → DAG → Prop
  localCheck : Production → DAG → Prop
  insert : DAG → Production → DAG
  validOrder : DAG → Order → Prop
  toposort : DAG → Option Order
  parse : CNF33 → Option ProofTree
  dfsCost : Graph → Nat
  cycleCost : (f : CNF33) → Fin (clauseCount f) → Nat
  topoCost : DAG → Nat
  totalCost : CNF33 → Nat

-- The description's stated properties, expressed as assumptions.
structure Laws (S : Signature) : Prop where
  initialRule : S.initial = S.UNSAT
  orderContext : ∀ p h, S.contextAllows p h ↔
    S.localCheck p h ∧ ∃ o, S.toposort (S.insert h p) = some o
  topoCorrect : ∀ h o, S.toposort h = some o → S.validOrder h o
  generatedER : ∀ f t, S.generated f t → S.extendedResolution f t
  dfsLinear : ∃ k : Nat, ∀ f,
    S.dfsCost (S.graph f) ≤ k * (S.inputSize f + 1)
  cycleLinear : ∃ k : Nat, ∀ f i,
    S.cycleCost f i ≤ k * (S.inputSize f + 1)
  topoLinear : ∃ k : Nat, ∀ h,
    S.topoCost h ≤ k * (S.dagSize h + 1)

-- The intended compression and parser guarantees remain conjectural.
-- Stating them here does not establish a model satisfying them.
structure ProposedClaims (S : Signature) : Prop where
  linearCompression : ∃ k : Nat, ∀ f t,
    S.resolution f t → ∃ t',
      Steps S.compressStep t t' ∧
      S.extendedResolution f t' ∧ S.generated f t' ∧
      S.proofSize t' ≤ k * (S.inputSize f + 1)
  linearERBound : ∃ k : Nat, ∀ f, S.unsat f → ∃ t,
    S.extendedResolution f t ∧ S.generated f t ∧
    S.proofSize t ≤ k * (S.inputSize f + 1)
  parserSound : ∀ f t, S.parse f = some t →
    S.generated f t ∧ S.unsat f
  parserComplete : ∀ f, S.unsat f → ∃ t, S.parse f = some t
  quadraticCost : ∃ k : Nat, ∀ f,
    S.totalCost f ≤ k * (S.inputSize f + 1)^2

/-!
## Deductions independent of representation
The proofs below use only the abstract laws. No implementation of any
component is selected. A separate claim is used only as an explicit premise.
-/

theorem accepted_production_has_order {S : Signature} (L : Laws S)
    (p : S.Production) (h : S.DAG) (hp : S.contextAllows p h) :
    S.localCheck p h ∧ ∃ o, S.validOrder (S.insert h p) o := by
  have hc := (L.orderContext p h).mp hp
  obtain ⟨o, ho⟩ := hc.2
  exact ⟨hc.1, o, L.topoCorrect (S.insert h p) o ho⟩

theorem no_order_blocks_production {S : Signature} (L : Laws S)
    (p : S.Production) (h : S.DAG)
    (hn : ¬ ∃ o, S.validOrder (S.insert h p) o) :
    ¬ S.contextAllows p h := by
  intro hp
  exact hn (accepted_production_has_order L p h hp).2

theorem generated_certificate_is_ER {S : Signature} (L : Laws S)
    (f : S.CNF33) (t : S.ProofTree) (hg : S.generated f t) :
    S.extendedResolution f t :=
  L.generatedER f t hg

-- Logical consequences of the proposed compression law, conditional on
-- existence of an original resolution refutation for every UNSAT input.
theorem compression_implies_bound {S : Signature}
    (resolutionComplete : ∀ f, S.unsat f → ∃ t, S.resolution f t)
    (compression : ∃ k : Nat, ∀ f t,
      S.resolution f t → ∃ t',
        Steps S.compressStep t t' ∧ S.extendedResolution f t' ∧
        S.generated f t' ∧ S.proofSize t' ≤ k * (S.inputSize f + 1)) :
    ∃ k : Nat, ∀ f, S.unsat f → ∃ t,
      S.extendedResolution f t ∧ S.generated f t ∧
      S.proofSize t ≤ k * (S.inputSize f + 1) := by
  obtain ⟨k, hk⟩ := compression
  refine ⟨k, ?_⟩
  intro f hf
  obtain ⟨t, ht⟩ := resolutionComplete f hf
  obtain ⟨t', _, her, hgen, hsize⟩ := hk f t ht
  exact ⟨t', her, hgen, hsize⟩

#print axioms accepted_production_has_order
#print axioms no_order_blocks_production
#print axioms generated_certificate_is_ER
#print axioms compression_implies_bound

/-!
## Independence test for the current abstract laws
This is a model of Signature and Laws, not an interpretation of actual
extended resolution. Both certificate predicates coincide and every input
has a certificate. Nevertheless, the assigned certificate sizes are
quadratic. Hence the current laws alone do not imply the linear bound.
-/

def QuadraticModel : Signature where
  CNF33 := Nat
  Graph := Unit
  ProofTree := Nat
  Production := Unit
  DAG := Unit
  Order := Unit
  DFSResult := Unit
  CycleResult := Unit
  inputSize := fun n => n
  clauseCount := fun _ => 1
  proofSize := fun t => (t + 1) * (t + 1)
  dagSize := fun _ => 0
  unsat := fun _ => True
  resolution := fun f t => f = t
  extendedResolution := fun f t => f = t
  compressStep := fun t u => t = u
  graph := fun _ => ()
  dfs := fun _ => ()
  findCycle := fun _ _ => ()
  initial := ()
  UNSAT := ()
  ruleCount := 1
  ruleKind := fun _ => ⟨0, Nat.zero_lt_succ 0⟩
  generated := fun f t => f = t
  contextAllows := fun _ _ => False
  localCheck := fun _ _ => False
  insert := fun _ _ => ()
  validOrder := fun _ _ => True
  toposort := fun _ => some ()
  parse := fun f => some f
  dfsCost := fun _ => 0
  cycleCost := fun _ _ => 0
  topoCost := fun _ => 0
  totalCost := fun _ => 0

theorem quadratic_model_laws : Laws QuadraticModel where
  initialRule := rfl
  orderContext := by
    intro p h
    constructor
    · intro hf
      exact False.elim hf
    · intro h
      exact h.1
  topoCorrect := fun _ _ _ => True.intro
  generatedER := fun _ _ h => h
  dfsLinear := ⟨0, fun _ => Nat.zero_le _⟩
  cycleLinear := ⟨0, fun _ _ => Nat.zero_le _⟩
  topoLinear := ⟨0, fun _ => Nat.zero_le _⟩

theorem quadratic_model_resolution_complete :
    ∀ f, QuadraticModel.unsat f →
      ∃ t, QuadraticModel.resolution f t :=
  fun f _ => ⟨f, rfl⟩

theorem quadratic_model_no_linear_ER_bound :
    ¬ (∃ k : Nat, ∀ f, QuadraticModel.unsat f → ∃ t,
      QuadraticModel.extendedResolution f t ∧
      QuadraticModel.proofSize t ≤ k * (QuadraticModel.inputSize f + 1)) := by
  intro h
  obtain ⟨k, hk⟩ := h
  obtain ⟨t, he, hs⟩ := hk k True.intro
  change k = t at he
  subst t
  change (k + 1) * (k + 1) ≤ k * (k + 1) at hs
  have hlt : k * (k + 1) < (k + 1) * (k + 1) :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) (Nat.zero_lt_succ k)
  exact Nat.not_le_of_gt hlt hs

-- An unconditional result: the specified laws, even with resolution
-- completeness, are insufficient to derive the proposed linear bound.
theorem current_laws_do_not_imply_linear_bound :
    ¬ (∀ S : Signature, Laws S →
      (∀ f, S.unsat f → ∃ t, S.resolution f t) →
      ∃ k : Nat, ∀ f, S.unsat f → ∃ t,
        S.extendedResolution f t ∧ S.generated f t ∧
        S.proofSize t ≤ k * (S.inputSize f + 1)) := by
  intro h
  obtain ⟨k, hk⟩ := h QuadraticModel quadratic_model_laws
    quadratic_model_resolution_complete
  apply quadratic_model_no_linear_ER_bound
  refine ⟨k, ?_⟩
  intro f hf
  obtain ⟨t, he, _, hs⟩ := hk f hf
  exact ⟨t, he, hs⟩

#print axioms quadratic_model_laws
#print axioms quadratic_model_resolution_complete
#print axioms quadratic_model_no_linear_ER_bound
#print axioms current_laws_do_not_imply_linear_bound

end LightAxiomatization
