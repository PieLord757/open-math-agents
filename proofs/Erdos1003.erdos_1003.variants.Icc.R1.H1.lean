import OMAReductions.R_Erdos1003_erdos_1003_variants_Icc_R1
import Mathlib

/-! The product identity is `φ(n+i) = φ(n+i+1)` multiplied through by both radicals, so `φ` is
constant on `[n, n+k]`. -/

namespace E1003

lemma rad_pos (n : ℕ) : 0 < ∏ p ∈ n.primeFactors, p :=
  Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

/-- The product identity gives equal totients. -/
lemma totient_eq (A B : ℕ)
    (h : A * (∏ p ∈ A.primeFactors, (p - 1)) * (∏ q ∈ B.primeFactors, q) =
      B * (∏ q ∈ B.primeFactors, (q - 1)) * (∏ p ∈ A.primeFactors, p)) :
    Nat.totient A = Nat.totient B := by
  have hA := Nat.totient_mul_prod_primeFactors A
  have hB := Nat.totient_mul_prod_primeFactors B
  rw [← hA, ← hB] at h
  have hPA := rad_pos A
  have hPB := rad_pos B
  have : Nat.totient A * ((∏ p ∈ A.primeFactors, p) * (∏ q ∈ B.primeFactors, q)) =
      Nat.totient B * ((∏ p ∈ A.primeFactors, p) * (∏ q ∈ B.primeFactors, q)) := by
    calc _ = Nat.totient A * (∏ p ∈ A.primeFactors, p) * (∏ q ∈ B.primeFactors, q) := by ring
      _ = Nat.totient B * (∏ q ∈ B.primeFactors, q) * (∏ p ∈ A.primeFactors, p) := h
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hPA hPB) this

theorem bridge : OMA.R_Erdos1003_erdos_1003_variants_Icc_R1.H1 := by
  intro hyp k hk
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨n, hn, _, hchain⟩ := hyp k hk (B + 1)
  have hstep : ∀ i, i < k → Nat.totient (n + i) = Nat.totient (n + i + 1) :=
    fun i hi => totient_eq _ _ (hchain i hi)
  have hall : ∀ j, j ≤ k → Nat.totient n = Nat.totient (n + j) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [ih (by omega), hstep j (by omega)]
      rfl
  have hmem : n ∈ {n : ℕ | ∀ i ∈ Set.Icc 1 k, Nat.totient n = Nat.totient (n + i)} :=
    fun i hi => hall i hi.2
  have := hB hmem
  omega

end E1003

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_variants_Icc_R1.H1 := E1003.bridge
