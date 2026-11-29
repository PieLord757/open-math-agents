import OMAStatements.S_mo_118616

-- Proof of mo-118616: in a commutative group g⁻¹ * x = x * g⁻¹, so the left-translate sum is the
-- right-translate sum for g⁻¹, which is summable by hypothesis.

theorem OMA.solution : type_of% @OMA.S_mo_118616.main := by
  intro G _ f h g
  simpa [mul_comm] using h g⁻¹
