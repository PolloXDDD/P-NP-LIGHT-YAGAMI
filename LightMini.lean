import Mathlib

/-!
Compact axiomatic reconstruction of the proposed ER argument.
Clause identifiers C and variable identifiers V are arbitrary finite types.
No grammar, ER encoding, or implementation of a search algorithm is assumed.
The incidence bound is proved by double counting; the ER laws below are hypotheses.
Uses the existing theorem of Hall from Mathlib.
-/
namespace LightStructuralInvariant

universe u v
variable {C : Type u} {V : Type v}
variable [Fintype C] [DecidableEq V]

structure Instance (C : Type u) (V : Type v) where
  neighbors : C → Finset V
  polarity : C → V → Bool

def Satisfiable (F : Instance C V) : Prop :=
  ∃ a : V → Bool, ∀ c, ∃ x ∈ F.neighbors c, a x = F.polarity c x

def OccurrenceBound (F : Instance C V) : Prop :=
  ∀ x : V, (Finset.univ.filter (fun c : C => x ∈ F.neighbors c)).card ≤ 3

def WidthBound (F : Instance C V) : Prop :=
  ∀ c, (F.neighbors c).card ≤ 3

-- An injective selection of incident variables gives a satisfying valuation.
theorem matching_satisfies (F : Instance C V) (f : C → V)
    (hf : Function.Injective f) (hm : ∀ c, f c ∈ F.neighbors c) :
    Satisfiable F := by
  classical
  let a : V → Bool := fun x =>
    if h : ∃ c, f c = x then F.polarity (Classical.choose h) x else false
  refine ⟨a, fun c => ⟨f c, hm c, ?_⟩⟩
  have h : ∃ d, f d = f c := ⟨c, rfl⟩
  have he : Classical.choose h = c := hf (Classical.choose_spec h)
  change (if h' : ∃ d, f d = f c then
    F.polarity (Classical.choose h') (f c) else false) = F.polarity c (f c)
  rw [dite_eq_left h, he]

-- Hall's theorem is a proved library result, not an added axiom.
theorem hall_satisfies (F : Instance C V)
    (h : ∀ s : Finset C, s.card ≤ (s.biUnion F.neighbors).card) :
    Satisfiable F := by
  classical
  have hm : ∃ f : C → V, Function.Injective f ∧
      ∀ c, f c ∈ F.neighbors c := by
    exact (Finset.all_card_le_biUnion_card_iff_existsInjective' F.neighbors).mp h
  obtain ⟨f, hf, hmem⟩ := hm
  exact matching_satisfies F f hf hmem

-- Count the very same incidences from the clause side and the variable side.
omit [Fintype C] in
theorem incidence_identity (F : Instance C V) (s : Finset C) :
    s.sum (fun c => (F.neighbors c).card) =
      (s.biUnion F.neighbors).sum
        (fun x => (s.filter (fun c => x ∈ F.neighbors c)).card) := by
  classical
  let t := s.biUnion F.neighbors
  change s.sum (fun c => (F.neighbors c).card) =
    t.sum (fun x => (s.filter (fun c => x ∈ F.neighbors c)).card)
  calc
    _ = s.sum (fun c => t.sum (fun x => if x ∈ F.neighbors c then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro c hc
      have he : t.filter (fun x => x ∈ F.neighbors c) = F.neighbors c := by
        ext x
        constructor
        · intro hx
          exact (Finset.mem_filter.mp hx).2
        · intro hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c, hc, hx⟩, hx⟩
      calc
        (F.neighbors c).card = (t.filter (fun x => x ∈ F.neighbors c)).card :=
          congrArg Finset.card he.symm
        _ = _ := by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = t.sum (fun x => s.sum (fun c => if x ∈ F.neighbors c then 1 else 0)) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]

-- Each variable can account for at most three incidences.
theorem incidence_upper (F : Instance C V) (h : OccurrenceBound F) (s : Finset C) :
    s.sum (fun c => (F.neighbors c).card) ≤ 3 * (s.biUnion F.neighbors).card := by
  classical
  rw [incidence_identity]
  calc
    _ ≤ (s.biUnion F.neighbors).sum (fun _ => 3) := by
      apply Finset.sum_le_sum
      intro x hx
      apply le_trans (Finset.card_le_card ?_) (h x)
      intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩
    _ = _ := by simp [Nat.mul_comm]

-- Direct Hall corollary, independent of the representation of the clauses.
theorem strict_three_three_sat (F : Instance C V)
    (hw : ∀ c, (F.neighbors c).card = 3) (ho : OccurrenceBound F) :
    Satisfiable F := by
  apply hall_satisfies F
  intro s
  have h := incidence_upper F ho s
  have he : s.sum (fun c => (F.neighbors c).card) = 3 * s.card := by
    simp [hw, Nat.mul_comm]
  rw [he] at h
  omega

-- Any sound ER system has no refutations on the strict class.
theorem strict_no_ER (F : Instance C V)
    (hw : ∀ c, (F.neighbors c).card = 3) (ho : OccurrenceBound F)
    {Proof : Type} (ER : Proof → Prop)
    (sound : ∀ p, ER p → ¬ Satisfiable F) : ∀ p, ¬ ER p :=
  fun p hp => sound p hp (strict_three_three_sat F hw ho)

end LightStructuralInvariant

namespace LightMini

/- ER, grammar productions, the DAG and the parser are primitive objects.
   The laws are explicit obligations, not established facts about ER. -/
structure Model where
  Input : Type
  Proof : Type
  Production : Type
  DAG : Type
  UNSAT : Production
  n : Input → Nat
  size : Proof → Nat
  unsat : Input → Prop
  ER : Input → Proof → Prop
  generated : Input → Proof → Prop
  parse : Input → Option Proof
  initial : ∀ f, unsat f → ∃ p, ER f p
  sound : ∀ f p, ER f p → unsat f
  k : Nat
  -- Local progress of compression, not an assumed global bound.
  shorten : ∀ f p, ER f p → k * (n f + 1) < size p →
    ∃ q, ER f q ∧ size q < size p
  -- Grammar and graph-search obligations, with no concrete representation.
  generatesShort : ∀ f p, ER f p → size p ≤ k * (n f + 1) → generated f p
  grammarSound : ∀ f p, generated f p → ER f p
  parseSound : ∀ f p, parse f = some p → generated f p
  parseCovers : ∀ f p, generated f p → ∃ q, parse f = some q
  clauses : Input → Nat
  topoCalls : Input → Nat
  dfsCost : Input → Nat
  cycleCost : Input → Nat -- maximum cost per clause
  topoCost : Input → Nat -- maximum cost per topological sort
  work : Input → Nat
  c : Nat
  clauseBound : ∀ f, clauses f ≤ n f + 1
  topoBound : ∀ f, topoCalls f ≤ n f + 1
  dfsLinear : ∀ f, dfsCost f ≤ c * (n f + 1)
  cycleLinear : ∀ f, cycleCost f ≤ c * (n f + 1)
  topoLinear : ∀ f, topoCost f ≤ c * (n f + 1)
  -- All operations, including parser overhead, must be charged here.
  accounting : ∀ f, work f ≤ dfsCost f + clauses f * cycleCost f +
    topoCalls f * topoCost f

-- Descent gives compression for every valid starting proof.
theorem compress (M : Model) (f : M.Input) (fuel : Nat) :
    ∀ p, M.ER f p → M.size p ≤ fuel →
      ∃ q, M.ER f q ∧ M.size q ≤ M.k * (M.n f + 1) := by
  induction fuel with
  | zero =>
    intro p hp hs
    exact ⟨p, hp, by omega⟩
  | succ fuel ih =>
    intro p hp hs
    by_cases h : M.size p ≤ M.k * (M.n f + 1)
    · exact ⟨p, hp, h⟩
    · obtain ⟨q, hq, hd⟩ := M.shorten f p hp (by omega)
      exact ih q hq (by omega)

theorem ER_bound (M : Model) (f : M.Input) (h : M.unsat f) :
    ∃ q, M.ER f q ∧ M.size q ≤ M.k * (M.n f + 1) := by
  obtain ⟨p, hp⟩ := M.initial f h
  exact compress M f (M.size p) p hp (Nat.le_refl _)

theorem parser_correct (M : Model) (f : M.Input) :
    (∃ p, M.parse f = some p) ↔ M.unsat f := by
  constructor
  · rintro ⟨p, hp⟩
    exact M.sound f p (M.grammarSound f p (M.parseSound f p hp))
  · intro h
    obtain ⟨p, hp, hs⟩ := ER_bound M f h
    exact M.parseCovers f p (M.generatesShort f p hp hs)

theorem quadratic (M : Model) (f : M.Input) :
    M.work f ≤ 3 * M.c * (M.n f + 1)^2 := by
  let t := M.n f + 1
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
    _ = 3 * M.c * (M.n f + 1)^2 := by dsimp [t]; ring

-- Combined conclusion of the proposed abstract argument.
theorem argument (M : Model) (f : M.Input) :
    ((∃ p, M.parse f = some p) ↔ M.unsat f) ∧
      M.work f ≤ 3 * M.c * (M.n f + 1)^2 :=
  ⟨parser_correct M f, quadratic M f⟩

#print axioms LightStructuralInvariant.strict_three_three_sat
#print axioms LightStructuralInvariant.strict_no_ER
#print axioms compress
#print axioms ER_bound
#print axioms parser_correct
#print axioms quadratic
#print axioms argument
end LightMini
