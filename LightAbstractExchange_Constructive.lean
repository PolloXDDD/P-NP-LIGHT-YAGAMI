import Init

/-!
# Representation-independent compression by local exchange

The input, certificate, exchange relation and accounting blocks are abstract.
The laws below are candidate structural hypotheses for the proposed ER
compression, not established facts about extended resolution.

The linear bound is derived, not included as a field of the structure.
-/
namespace LightAbstractExchange

-- Only the accounting sizes are represented concretely, as natural numbers.
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

theorem total_le (k : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, x ≤ k) : total xs ≤ k * xs.length := by
  induction xs with
  | nil =>
    change 0 ≤ 0
    exact Nat.le_refl 0
  | cons x xs ih =>
    have hx : x ≤ k := h x (List.Mem.head xs)
    have hxs : ∀ y ∈ xs, y ≤ k := by
      intro y hy
      exact h y (List.Mem.tail x hy)
    calc
      total (x :: xs) = x + total xs := rfl
      _ ≤ k + k * xs.length := Nat.add_le_add hx (ih hxs)
      _ = k * xs.length + k := Nat.add_comm k (k * xs.length)
      _ = k * (x :: xs).length := (Nat.mul_succ k xs.length).symm

structure System where
  Input : Type
  Certificate : Type
  inputSize : Input → Nat
  size : Certificate → Nat
  valid : Input → Certificate → Prop
  exchange : Input → Certificate → Certificate → Prop
  blocks : Input → Certificate → List Nat
  capacity : Nat
  unsat : Input → Prop
  initial : ∀ f, unsat f → ∃ p, valid f p
  preserve : ∀ f p q, valid f p → exchange f p q → valid f q
  decrease : ∀ f p q, exchange f p q → size q < size p
  progress : ∀ f p, valid f p →
    (¬ ∃ q, exchange f p q) ∨ (∃ q, exchange f p q)
  accounting : ∀ f p, valid f p → (¬ ∃ q, exchange f p q) →
    size p = total (blocks f p)
  blockCount : ∀ f p, valid f p → (¬ ∃ q, exchange f p q) →
    (blocks f p).length ≤ inputSize f + 1
  localCapacity : ∀ f p, valid f p → (¬ ∃ q, exchange f p q) →
    ∀ b ∈ blocks f p, b ≤ capacity

def Terminal (S : System) (f : S.Input) (p : S.Certificate) : Prop :=
  ¬ ∃ q, S.exchange f p q

-- Finite reachability, without specifying how exchanges are implemented.
inductive Reach (S : System) (f : S.Input) :
    S.Certificate → S.Certificate → Prop where
  | refl (p : S.Certificate) : Reach S f p p
  | step {p q r : S.Certificate} :
      S.exchange f p q → Reach S f q r → Reach S f p r

-- Every valid object can be normalized by strictly decreasing exchanges.
theorem normalizeAux (S : System) (f : S.Input) (fuel : Nat) :
    ∀ p, S.valid f p → S.size p ≤ fuel →
      ∃ q, Reach S f p q ∧ S.valid f q ∧ Terminal S f q := by
  induction fuel with
  | zero =>
    intro p hp hs
    rcases S.progress f p hp with ht | ⟨q, hq⟩
    · exact ⟨p, Reach.refl p, hp, ht⟩
    · have hd := S.decrease f p q hq
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hd hs))
  | succ fuel ih =>
    intro p hp hs
    rcases S.progress f p hp with ht | ⟨q, hq⟩
    · exact ⟨p, Reach.refl p, hp, ht⟩
    · have hd := S.decrease f p q hq
      have hqsize : S.size q ≤ fuel :=
        Nat.le_of_succ_le_succ (Nat.le_trans hd hs)
      obtain ⟨r, hr, hv, ht⟩ := ih q (S.preserve f p q hp hq) hqsize
      exact ⟨r, Reach.step hq hr, hv, ht⟩

theorem normalize (S : System) (f : S.Input) (p : S.Certificate)
    (hp : S.valid f p) :
    ∃ q, Reach S f p q ∧ S.valid f q ∧ Terminal S f q :=
  normalizeAux S f (S.size p) p hp (Nat.le_refl _)

-- The global bound follows from the local accounting laws.
theorem terminal_linear (S : System) (f : S.Input) (p : S.Certificate)
    (hp : S.valid f p) (ht : Terminal S f p) :
    S.size p ≤ S.capacity * (S.inputSize f + 1) := by
  calc
    S.size p = total (S.blocks f p) := S.accounting f p hp ht
    _ ≤ S.capacity * (S.blocks f p).length :=
      total_le S.capacity (S.blocks f p) (S.localCapacity f p hp ht)
    _ ≤ S.capacity * (S.inputSize f + 1) :=
      Nat.mul_le_mul_left S.capacity (S.blockCount f p hp ht)

-- Starting from ANY valid certificate, not necessarily a short one.
theorem abstract_compression (S : System) (f : S.Input)
    (p : S.Certificate) (hp : S.valid f p) :
    ∃ q, Reach S f p q ∧ S.valid f q ∧
      S.size q ≤ S.capacity * (S.inputSize f + 1) := by
  obtain ⟨q, hr, hq, ht⟩ := normalize S f p hp
  exact ⟨q, hr, hq, terminal_linear S f q hq ht⟩

-- One uniform coefficient for all inputs in the abstract system.
theorem abstract_linear_bound (S : System) :
    ∃ k : Nat, ∀ f, S.unsat f → ∃ q, S.valid f q ∧
      S.size q ≤ k * (S.inputSize f + 1) := by
  refine ⟨S.capacity, ?_⟩
  intro f hf
  obtain ⟨p, hp⟩ := S.initial f hf
  obtain ⟨q, _, hq, hb⟩ := abstract_compression S f p hp
  exact ⟨q, hq, hb⟩

#print axioms total_le
#print axioms normalizeAux
#print axioms normalize
#print axioms terminal_linear
#print axioms abstract_compression
#print axioms abstract_linear_bound

end LightAbstractExchange
