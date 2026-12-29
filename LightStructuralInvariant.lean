import Mathlib

/-!
Representation-independent incidence invariant for bounded-occurrence CNF.
Clause identifiers C and variable identifiers V are arbitrary finite types.
No grammar, ER encoding, or implementation of a search algorithm is assumed.
The incidence bound is proved by double counting, not postulated.
Uses the existing theorem of Hall from Mathlib.
-/
namespace LightStructuralInvariant

universe u v
variable {C : Type u} {V : Type v}
variable [Fintype C] [DecidableEq C] [DecidableEq V]

structure Instance (C : Type u) (V : Type v) where
  neighbors : C → Finset V
  polarity : C → V → Bool

def Satisfiable (F : Instance C V) : Prop :=
  ∃ a : V → Bool, ∀ c, ∃ x ∈ F.neighbors c, a x = F.polarity c x

def OccurrenceBound (F : Instance C V) : Prop :=
  ∀ x : V, (Finset.univ.filter (fun c : C => x ∈ F.neighbors c)).card ≤ 3

def WidthBound (F : Instance C V) : Prop :=
  ∀ c, (F.neighbors c).card ≤ 3

def deficit (F : Instance C V) (s : Finset C) : Nat :=
  s.sum (fun c => 3 - (F.neighbors c).card)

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
  rw [dif_pos h, he]

-- Hall's theorem is a proved library result, not an added axiom.
theorem hall_satisfies (F : Instance C V)
    (h : ∀ s : Finset C, s.card ≤ (s.biUnion F.neighbors).card) :
    Satisfiable F := by
  classical
  have hm : ∃ f : C → V, Function.Injective f ∧
      ∀ c, f c ∈ F.neighbors c := by
    first
    | exact (Finset.all_card_le_biUnion_card_iff_existsInjective' F.neighbors).mp h
    | exact (Finset.all_card_le_biUnion_card_iff_exists_injective' F.neighbors).mp h
    | exact (Finset.all_card_le_biUnion_card_iff_existsInjective F.neighbors).mp h
    | exact (Finset.all_card_le_biUnion_card_iff_exists_injective F.neighbors).mp h
  obtain ⟨f, hf, hmem⟩ := hm
  exact matching_satisfies F f hf hmem

-- Count the very same incidences from the clause side and the variable side.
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

-- Counting missing slots converts local width constraints to a global inequality.
theorem deficit_identity (F : Instance C V) (h : WidthBound F) (s : Finset C) :
    s.sum (fun c => (F.neighbors c).card) + deficit F s = 3 * s.card := by
  classical
  unfold deficit
  rw [← Finset.sum_add_distrib]
  calc
    _ = s.sum (fun _ => 3) := by
      apply Finset.sum_congr rfl
      intro c hc
      have hw := h c
      omega
    _ = _ := by simp [Nat.mul_comm]

theorem incidence_deficit (F : Instance C V) (hw : WidthBound F)
    (ho : OccurrenceBound F) (s : Finset C) :
    3 * s.card ≤ 3 * (s.biUnion F.neighbors).card + deficit F s := by
  have h2 := incidence_upper F ho s
  have h3 := deficit_identity F hw s
  omega

-- Every UNSAT instance in this class has a Hall-deficient clause subset.
-- Moreover, that subset must have at least three missing literal slots.
theorem unsat_obstruction (F : Instance C V) (hw : WidthBound F)
    (ho : OccurrenceBound F) (hu : ¬ Satisfiable F) :
    ∃ s : Finset C, (s.biUnion F.neighbors).card < s.card ∧
      3 ≤ deficit F s := by
  classical
  have hn : ¬ (∀ s : Finset C, s.card ≤ (s.biUnion F.neighbors).card) :=
    fun h => hu (hall_satisfies F h)
  push_neg at hn
  obtain ⟨s, hs⟩ := hn
  have hd := incidence_deficit F hw ho s
  exact ⟨s, hs, by omega⟩

-- General sufficient condition: no subset has three missing literal slots.
theorem small_deficit_sat (F : Instance C V) (hw : WidthBound F)
    (ho : OccurrenceBound F) (hd : ∀ s : Finset C, deficit F s < 3) :
    Satisfiable F := by
  classical
  by_contra hu
  obtain ⟨s, _, hs⟩ := unsat_obstruction F hw ho hu
  exact (Nat.not_lt_of_ge hs) (hd s)

-- The strict 3-3-CNF case, with three distinct variables in every clause.
theorem strict_three_three_sat (F : Instance C V)
    (h : ∀ c, (F.neighbors c).card = 3) (ho : OccurrenceBound F) :
    Satisfiable F := by
  apply small_deficit_sat F (fun c => le_of_eq (h c)) ho
  intro s
  simp [deficit, h]

#print axioms matching_satisfies
#print axioms hall_satisfies
#print axioms incidence_identity
#print axioms incidence_upper
#print axioms deficit_identity
#print axioms incidence_deficit
#print axioms unsat_obstruction
#print axioms small_deficit_sat
#print axioms strict_three_three_sat

end LightStructuralInvariant
