import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2
open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2.H3 := by
  intro n p L hp hn hdvd j hj
  rw [Finset.mem_Icc] at hj
  have hpos : 0 < p := hp.pos
  have hP2 : 2 ≤ p ^ j := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hpos hj.1)
  have h1 : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
  have hmod : n % p ^ j = p ^ j - 1 := by
    obtain ⟨m, hm⟩ := h1
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h] at hm
      · exact h
    have hn' : n = p ^ j * (m - 1) + (p ^ j - 1) := by
      zify [hm1, (by omega : 1 ≤ p ^ j)] at hm ⊢
      linear_combination hm
    rw [hn', Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  omega
