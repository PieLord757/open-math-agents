import OMAStatements.S_oeis_a099188
import Mathlib

-- Reduction oeis-a099188.R1 of A099188: a(n) = 2*ceiling(n/sqrt(2)).
-- Credit: @PieLord757
-- Proved here: the lower bound. Every path of total length t to (x, y) has t >= 0,
-- x^2 + y^2 <= t^2 (Cauchy-Schwarz at each join) and t = x + y mod 2 (as l^2 = x^2 + y^2 forces
-- l = x + y mod 2), so a path to (n, n) has even length at least n * sqrt 2.
-- What remains is that the bound is attained: H1 for n <= 100, H2 for n > 100.

namespace OMA.R_oeis_a099188_R1

open OMA.S_oeis_a099188

/-- The bound is attained for `n ≤ 100`. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → Path (n : ℤ) n (2 * ⌈(n : ℝ) / Real.sqrt 2⌉)

/-- The bound is attained for `n > 100`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → Path (n : ℤ) n (2 * ⌈(n : ℝ) / Real.sqrt 2⌉)

lemma even_mul_pred (l : ℤ) : Even (l * (l - 1)) := by
  rcases Int.even_or_odd l with h | h
  · exact h.mul_right _
  · exact (h.sub_odd odd_one).mul_left _

lemma path_inv {x y t : ℤ} (h : Path x y t) :
    0 ≤ t ∧ x ^ 2 + y ^ 2 ≤ t ^ 2 ∧ Even (t - x - y) := by
  induction h with
  | zero => exact ⟨le_rfl, by norm_num, by norm_num⟩
  | edge x y l hl h =>
    refine ⟨hl, le_of_eq h, ?_⟩
    have e : l - x - y = x * (x - 1) + y * (y - 1) - l * (l - 1) := by
      linear_combination (-1 : ℤ) * h
    rw [e]
    exact ((even_mul_pred x).add (even_mul_pred y)).sub (even_mul_pred l)
  | @join x y t u v s _ _ ih1 ih2 =>
    obtain ⟨ht, hxy, he1⟩ := ih1
    obtain ⟨hs, huv, he2⟩ := ih2
    refine ⟨by omega, ?_, ?_⟩
    · have cs : (x * u + y * v) ^ 2 ≤ (t * s) ^ 2 := by
        have h1 : (x * u + y * v) ^ 2 ≤ (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) := by
          nlinarith [sq_nonneg (x * v - y * u)]
        have h2 : (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) ≤ t ^ 2 * s ^ 2 :=
          mul_le_mul hxy huv (by positivity) (by positivity)
        nlinarith
      have hts : 0 ≤ t * s := mul_nonneg ht hs
      have key : x * u + y * v ≤ t * s := by
        by_contra hc
        push_neg at hc
        nlinarith
      nlinarith
    · have e : t + s - (x + u) - (y + v) = (t - x - y) + (s - u - v) := by ring
      rw [e]
      exact he1.add he2

lemma lower (n : ℕ) (t : ℤ) (h : Path (n : ℤ) n t) : 2 * ⌈(n : ℝ) / Real.sqrt 2⌉ ≤ t := by
  obtain ⟨ht, hsq, he⟩ := path_inv h
  obtain ⟨k, hk⟩ : ∃ k : ℤ, t = 2 * k := by
    obtain ⟨r, hr⟩ := he
    exact ⟨r + n, by omega⟩
  have hk0 : 0 ≤ k := by omega
  have hint : (n : ℤ) ^ 2 ≤ 2 * k ^ 2 := by rw [hk] at hsq; nlinarith
  have hreal : ((n : ℝ)) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by exact_mod_cast hint
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hkr : (0 : ℝ) ≤ k := by exact_mod_cast hk0
  have hle : (n : ℝ) ≤ k * Real.sqrt 2 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hks : (k * Real.sqrt 2) ^ 2 = 2 * (k : ℝ) ^ 2 := by rw [mul_pow, hsq2]; ring
    by_contra hc
    push_neg at hc
    have hpos : 0 ≤ k * Real.sqrt 2 := mul_nonneg hkr hs2.le
    nlinarith
  have hdiv : (n : ℝ) / Real.sqrt 2 ≤ k := by
    rw [div_le_iff₀ hs2]; exact hle
  have hc : ⌈(n : ℝ) / Real.sqrt 2⌉ ≤ k := Int.ceil_le.mpr hdiv
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099188.main := by
  intro h1 h2 n
  refine ⟨?_, fun t ht => lower n t ht⟩
  by_cases hn : n ≤ 100
  · exact h1 n hn
  · exact h2 n (by omega)

end OMA.R_oeis_a099188_R1
