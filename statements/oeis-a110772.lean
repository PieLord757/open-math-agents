import Mathlib

/-!
# A110772: least unused number keeping every partial concatenation prime

Source: https://oeis.org/A110772
Credit: @PieLord757

Name: Beginning with 2, least number not occurring earlier such that every partial concatenation
is prime. Offset 1.

Conjecture (in the comments): every odd number not divisible by 5 is a member.

Conventions:
* Concatenation is decimal: `concat x m = x * 10 ^ (number of decimal digits of m) + m`.
* `state n` holds the list a(1), ..., a(n) and the concatenation c(n) of those terms. The next
  term is the least positive m not in the list with `concat c(n) m` prime (`sInf`; such m are
  assumed by the definition, which falls back to 0 if there were none).
* "number" means positive integer. The conjecture is stated as: every positive odd m not
  divisible by 5 equals a(n) for some n ≥ 1 (m = 1 included, as in the
  literal reading of the comment).
-/

namespace OMA.S_oeis_a110772

/-- Decimal concatenation of `x` and `m`. -/
def concat (x m : ℕ) : ℕ := x * 10 ^ (Nat.digits 10 m).length + m

/-- The terms a(1), ..., a(n + 1) and their concatenation. -/
noncomputable def state : ℕ → List ℕ × ℕ
  | 0 => ([2], 2)
  | n + 1 =>
    let s := state n
    let m := sInf {m : ℕ | 0 < m ∧ m ∉ s.1 ∧ (concat s.2 m).Prime}
    (s.1 ++ [m], concat s.2 m)

/-- A110772(n), for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (state (n - 1)).1.getLastD 0

/-- The conjecture: every odd number not divisible by 5 is a term. -/
theorem main : ∀ m : ℕ, 0 < m → Odd m → ¬ 5 ∣ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a110772
