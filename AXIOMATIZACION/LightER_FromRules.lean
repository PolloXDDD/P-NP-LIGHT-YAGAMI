import Mathlib

/-! An axiomatic, representation-independent fragment of actual resolution.
    The extension premises are exactly the three clauses of z ↔ (a ∧ b).
    They are available in ER when z is introduced fresh in the correct order.
    Clause equality below means equality of sets of literals, not an extra
    inference rule. No global proof-size or parser hypothesis is postulated. -/
namespace LightER

abbrev Clause (L : Type u) := L → Prop

def unit {L : Type u} (a : L) : Clause L := fun x => x = a
def join {L : Type u} (C D : Clause L) : Clause L := fun x => C x ∨ D x

inductive Derives {L : Type u} (neg : L → L) (Γ : Clause L → Prop) :
    Clause L → Prop where
  | input {C} : Γ C → Derives neg Γ C
  | same {C D} : Derives neg Γ C → (∀ x, C x ↔ D x) → Derives neg Γ D
  | resolve {C D} (a : L) :
      Derives neg Γ (join C (unit a)) →
      Derives neg Γ (join D (unit (neg a))) →
      Derives neg Γ (join C D)

variable {L : Type u} {neg : L → L} {Γ : Clause L → Prop}

/-- The actual conjunction extension clauses, with no representation of L. -/
def Gate (neg : L → L) (Γ : Clause L → Prop) (z a b : L) : Prop :=
  Derives neg Γ (join (unit (neg z)) (unit a)) ∧
  Derives neg Γ (join (unit (neg z)) (unit b)) ∧
  Derives neg Γ (join (join (unit z) (unit (neg b))) (unit (neg a)))

/-- Two resolution inferences prove ¬z ∨ w for identical gate inputs.
    The calls to `same` merely reorder or contract a set of literals. -/
theorem duplicate_forward {z w a b : L}
    (hz : Gate neg Γ z a b) (hw : Gate neg Γ w a b) :
    Derives neg Γ (join (unit (neg z)) (unit w)) := by
  have h1 := Derives.resolve a hz.1 hw.2.2
  have h2 : Derives neg Γ
      (join (join (unit (neg z)) (unit w)) (unit (neg b))) := by
    apply Derives.same h1
    intro x
    simp only [join]
    tauto
  have h3 := Derives.resolve b hz.2.1 h2
  apply Derives.same h3
  intro x
  simp only [join]
  tauto

/-- Both directions: z and w with identical defining inputs are equivalent.
    This is a derived ER lemma, not an assumed exchange principle. -/
theorem duplicate_gate {z w a b : L}
    (hz : Gate neg Γ z a b) (hw : Gate neg Γ w a b) :
    Derives neg Γ (join (unit (neg z)) (unit w)) ∧
    Derives neg Γ (join (unit (neg w)) (unit z)) :=
  ⟨duplicate_forward hz hw, duplicate_forward hw hz⟩

/-- Different abstract gate definitions can have distinct truth values.
    Sharing the AND operation alone does not establish an exchange law. -/
theorem gate_shape_not_enough :
    ∃ a b c : Bool, (a && b) ≠ (a && c) :=
  ⟨true, true, false, by decide⟩

#print axioms duplicate_forward
#print axioms duplicate_gate
#print axioms gate_shape_not_enough
end LightER
