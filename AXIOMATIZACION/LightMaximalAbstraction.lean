import Mathlib

/-! Maximal abstraction of the local compression and recognition argument.
The structures specify laws, not implementations. All conclusions below
are theorems about arbitrary inhabitants of those structures.
No claim that actual extended resolution inhabits these structures is made. -/
namespace LightMaximalAbstraction

structure Compression where
  Input : Type
  Certificate : Type
  Witness : Type
  valid : Input → Certificate → Prop
  size : Certificate → Nat
  budget : Input → Nat
  obstruction : Input → Certificate → Witness → Prop
  capacity : ∀ f p, valid f p → budget f < size p →
    ∃ w, obstruction f p w
  exchange : ∀ f p w, valid f p → obstruction f p w →
    ∃ q, valid f q ∧ size q < size p

theorem shorten (C : Compression) (f : C.Input) (p : C.Certificate)
    (h : C.valid f p) (hl : C.budget f < C.size p) :
    ∃ q, C.valid f q ∧ C.size q < C.size p := by
  obtain ⟨w, hw⟩ := C.capacity f p h hl
  exact C.exchange f p w h hw

theorem compress (C : Compression) (f : C.Input) (fuel : Nat) :
    ∀ p, C.valid f p → C.size p ≤ fuel →
      ∃ q, C.valid f q ∧ C.size q ≤ C.budget f := by
  induction fuel with
  | zero =>
    intro p hp hs
    exact ⟨p, hp, by omega⟩
  | succ fuel ih =>
    intro p hp hs
    by_cases h : C.size p ≤ C.budget f
    · exact ⟨p, hp, h⟩
    · obtain ⟨q, hq, hd⟩ := shorten C f p hp (by omega)
      exact ih q hq (by omega)

theorem bound (C : Compression) (f : C.Input) (p : C.Certificate)
    (h : C.valid f p) : ∃ q, C.valid f q ∧ C.size q ≤ C.budget f :=
  compress C f (C.size p) p h (Nat.le_refl _)

structure Grammar where
  State : Type
  root : State
  step : State → State → Prop
  accepts : State → Prop
  observed : State → Prop
  rootObserved : observed root
  closed : ∀ s t, observed s → step s t → observed t

inductive Reach (G : Grammar) : G.State → Prop where
  | root : Reach G G.root
  | next {s t : G.State} : Reach G s → G.step s t → Reach G t

theorem reachable_observed (G : Grammar) (s : G.State) (h : Reach G s) :
    G.observed s := by
  induction h with
  | root => exact G.rootObserved
  | next _ hst ih => exact G.closed _ _ ih hst

theorem parseCovers (G : Grammar) (h : ∃ s, Reach G s ∧ G.accepts s) :
    ∃ s, G.observed s ∧ G.accepts s := by
  obtain ⟨s, hr, ha⟩ := h
  exact ⟨s, reachable_observed G s hr, ha⟩

theorem parser_correct (G : Grammar)
    (sound : ∀ s, G.observed s → Reach G s) :
    (∃ s, G.observed s ∧ G.accepts s) ↔
      (∃ s, Reach G s ∧ G.accepts s) := by
  constructor
  · rintro ⟨s, ho, ha⟩
    exact ⟨s, sound s ho, ha⟩
  · exact parseCovers G

-- No concrete grammar, labeling, observation algorithm, or ER encoding.
-- An abstract budget becomes linear only with a justified linear bound.
theorem linear_bound (C : Compression) (n : C.Input → Nat) (k : Nat)
    (linear : ∀ f, C.budget f ≤ k * (n f + 1))
    (f : C.Input) (p : C.Certificate) (h : C.valid f p) :
    ∃ q, C.valid f q ∧ C.size q ≤ k * (n f + 1) := by
  obtain ⟨q, hq, hs⟩ := bound C f p h
  exact ⟨q, hq, Nat.le_trans hs (linear f)⟩

#print axioms shorten
#print axioms bound
#print axioms reachable_observed
#print axioms parseCovers
#print axioms parser_correct
#print axioms linear_bound
end LightMaximalAbstraction
