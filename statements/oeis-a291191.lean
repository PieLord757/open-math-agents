import Mathlib

/-!
# A291191: representations of 2n+1 as x^2 + y^2 + z^2 + w^2 with 2^(x+y) + 2^(z+w) + 1 prime

Source: https://oeis.org/A291191
Credit: @PieLord757

Name: Number of ways to write 2*n+1 as x^2 + y^2 + z^2 + w^2, where x,y,z,w are nonnegative
integers with x <= y, z <= w and x + y < z + w such that 2^(x+y) + 2^(z+w) + 1 is prime.
Offset 1.

Zhi-Wei Sun (2017), in the comments:
  Conjecture: (i) a(n) > 0 for all n > 0, and a(n) = 1 only for n = 1, 2, 3, 6, 7, 11, 12, 16,
  19, 20, 23, 26, 63, 75, 98.

Conventions: a(n) counts quadruples (x, y, z, w) of natural numbers with the stated conditions
(every coordinate is at most 2n + 1, so the count is over a finite box). Part (i) is stated for
n ≥ 1 (the offset); "a(n) = 1 only for ..." is stated as an equivalence over n ≥ 1, since each
listed n does have a(n) = 1 (see the data).
-/

namespace OMA.S_oeis_a291191

/-- A291191(n): the number of (x, y, z, w) with x^2 + y^2 + z^2 + w^2 = 2n + 1, x ≤ y, z ≤ w,
x + y < z + w and 2^(x+y) + 2^(z+w) + 1 prime. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (2 * n + 2) ×ˢ Finset.range (2 * n + 2) ×ˢ Finset.range (2 * n + 2) ×ˢ
      Finset.range (2 * n + 2)).filter fun t : ℕ × ℕ × ℕ × ℕ =>
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = 2 * n + 1 ∧ t.1 ≤ t.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧
      t.1 + t.2.1 < t.2.2.1 + t.2.2.2 ∧ (2 ^ (t.1 + t.2.1) + 2 ^ (t.2.2.1 + t.2.2.2) + 1).Prime).card

/-- Sun's conjecture (i). -/
theorem main :
    (∀ n : ℕ, 0 < n → 0 < a n) ∧
    ∀ n : ℕ, 0 < n →
      (a n = 1 ↔ n ∈ ({1, 2, 3, 6, 7, 11, 12, 16, 19, 20, 23, 26, 63, 75, 98} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a291191
