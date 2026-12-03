import Mathlib

/-!
# OEIS A399821

The maximum size of an admissible tuple with consecutive gaps at most (2n)
is attained by arbitrarily far out clusters of consecutive primes.

Source: https://oeis.org/A399821
-/

namespace OMA.S_oeis_a399821

def boundedGaps (gap : ℕ) (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x < y →
    (¬ ∃ z ∈ s, x < z ∧ z < y) → y - x ≤ gap

def admissible (s : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r < p, ∀ x ∈ s, x % p ≠ r

def primeCluster (gap : ℕ) (s : Finset ℕ) : Prop :=
  s.Nonempty ∧ boundedGaps gap s ∧
    (∀ p ∈ s, Nat.Prime p) ∧
    (∀ x ∈ s, ∀ y ∈ s, ∀ p : ℕ, x < p → p < y → p.Prime → p ∈ s)

theorem main : ∀ n : ℕ,
    ∃ m : ℕ, IsGreatest
        {k : ℕ | ∃ s : Finset ℕ, admissible s ∧ boundedGaps (2 * n) s ∧ s.card = k} m ∧
      ∀ B : ℕ, ∃ s : Finset ℕ, primeCluster (2 * n) s ∧ s.card = m ∧
        ∀ p ∈ s, B < p := by
  sorry

end OMA.S_oeis_a399821
