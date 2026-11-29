import OMAReductions.R_Erdos1142_erdos_1142_R1
import Mathlib

/-! If infinitely many `n = 4290 m + 2145` have `n - 2^k` prime for every `1 ≤ k ≤ log₂ (n - 1)`,
then infinitely many `n` have the Erdős 1142 property, since `2^k < n ↔ k ≤ log₂ (n - 1)`. -/

namespace E1142

lemma prop_of (m : ℕ) (h : ∀ k ∈ Finset.Icc 1 (Nat.log 2 (4290 * m + 2144)),
    Nat.Prime (4290 * m + 2145 - 2 ^ k)) : Erdos1142.Erdos1142Prop (4290 * m + 2145) := by
  refine ⟨by omega, fun k hk hlt => ?_⟩
  apply h k
  rw [Finset.mem_Icc]
  refine ⟨hk, Nat.le_log_of_pow_le (by norm_num) (by omega)⟩

theorem bridge : OMA.R_Erdos1142_erdos_1142_R1.H1 := by
  intro hyp
  rw [Set.infinite_coe_iff]
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨m, hm, hprime⟩ := hyp B
  have hmem := hB (prop_of m hprime)
  omega

end E1142

theorem OMA.solution : OMA.R_Erdos1142_erdos_1142_R1.H1 := E1142.bridge
