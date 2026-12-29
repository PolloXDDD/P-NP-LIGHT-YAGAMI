import Mathlib

/-!
# Local axiomatization of compression and grammar recognition
No concrete representation of certificates, production states or labels is fixed.
The former global shortening and parser-coverage fields are now theorems.
Collision and traversal laws below are structural obligations for a real ER model.
The traversal is a finite trace; no polynomial bound on constructing it is asserted.
-/
namespace LightAxiomaticLocal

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

theorem ER_bound (S : Compression) (f : S.Input) (p : S.Proof)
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
      exact ⟨s, List.mem_cons_self, hs.trans (congrArg some hqp)⟩
    | none =>
      have hp' : firstOutput G ss = some p := by
        simpa [firstOutput, hs] using hp
      obtain ⟨t, ht, hout⟩ := ih hp'
      exact ⟨t, List.mem_cons_of_mem s ht, hout⟩

def parse (G : Grammar) (O : Observation G) : Option G.Proof :=
  firstOutput G O.seen

-- Coverage is derived from local transition closure, not assumed separately.
theorem parseCovers (G : Grammar) (O : Observation G) (p : G.Proof)
    (h : Generated G p) : ∃ q, parse G O = some q := by
  obtain ⟨s, hr, ho⟩ := h
  exact firstOutput_complete G O.seen s p (reachable_seen G O s hr) ho

theorem parser_correct (G : Grammar) (O : Observation G) :
    (∃ p, parse G O = some p) ↔ (∃ p, Generated G p) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨s, hs, ho⟩ := firstOutput_sound G O.seen p hp
    exact ⟨p, s, O.sound s hs, ho⟩
  · rintro ⟨p, hp⟩
    exact parseCovers G O p hp

#print axioms shorten
#print axioms ER_bound
#print axioms reachable_seen
#print axioms parseCovers
#print axioms parser_correct
end LightAxiomaticLocal
