import OMAStatements.S_oeis_a208296

-- Proof of oeis-a208296. Let p = prime(n+1) ≥ 5, so p ≡ 1 or 5 (mod 6).
-- A positive y with y^2 ≡ 1 (mod 3p) and y < 2p + 1 has p ∣ (y - 1)(y + 1), hence
-- y ∈ {1, p - 1, p + 1, 2p - 1}. The values p ± 1 are even and 1 is excluded, so the least odd
-- nontrivial root is 2p - 1 when p ≡ 1 (mod 6), and 2p + 1 when p ≡ 5 (mod 6), where 2p - 1 is a
-- multiple of 3. Writing p = 6t + 1 (resp. 6t + 5), every other conjunct is a polynomial identity.

namespace OMAProofA208296

theorem cand (p y : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hy : 0 < y) (hmod : y ^ 2 ≡ 1 [MOD 3 * p])
    (hlt : y < 2 * p + 1) :
    (y = 1 ∨ y = p + 1 ∨ y = p - 1 ∨ y = 2 * p - 1) ∧ 3 ∣ y ^ 2 - 1 := by
  have h1 : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ hy
  have hd : 3 * p ∣ y ^ 2 - 1 := (Nat.modEq_iff_dvd' h1).mp hmod.symm
  refine ⟨?_, (Dvd.intro p rfl).trans hd⟩
  obtain ⟨c, hc⟩ := hd
  have hy1 : 1 ≤ y := hy
  have key : (y - 1) * (y + 1) = p * (3 * c) := by
    zify [hy1, h1] at hc ⊢
    linear_combination hc
  rcases (Nat.Prime.dvd_mul hp).mp ⟨3 * c, key⟩ with ⟨d, hd⟩ | ⟨d, hd⟩
  · have hd2 : d ≤ 2 := by
      by_contra hd3
      push Not at hd3
      have := Nat.mul_le_mul_left p (show 3 ≤ d by omega)
      omega
    interval_cases d <;> omega
  · have hd2 : d ≤ 2 := by
      by_contra hd3
      push Not at hd3
      have := Nat.mul_le_mul_left p (show 3 ≤ d by omega)
      omega
    interval_cases d <;> omega

theorem modEq_of_eq {x m q : ℕ} (h : x ^ 2 = m * q + 1) : x ^ 2 ≡ 1 [MOD m] := by
  have h1 : 1 ≤ x ^ 2 := by omega
  exact ((Nat.modEq_iff_dvd' h1).mpr ⟨q, by omega⟩).symm

theorem not_modEq_of_lt {x y m : ℕ} (hx : x < m) (hy : y < m) (hne : x ≠ y) : ¬ x ≡ y [MOD m] := by
  intro h
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  exact hne h

theorem div_eq {x m q : ℕ} (hm : 1 < m) (h : x = m * q + 1) : x / m = q := by
  rw [h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm, add_zero]

theorem mod_eq {x m q : ℕ} (hm : 1 < m) (h : x = m * q + 1) : x % m = 1 := by
  rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

theorem core (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    let a := sInf {x : ℕ | 0 < x ∧ Odd x ∧ x ^ 2 ≡ 1 [MOD 3 * p] ∧ ¬ (x ≡ 1 [MOD 3 * p]) ∧
      ¬ (x ≡ 3 * p - 1 [MOD 3 * p])}
    let k := if p % 6 = 1 then p - 1 else p
    a = (if p % 6 = 1 then 2 * p - 1 else 2 * p + 1) ∧
    a ^ 2 = 8 * (k * (k + 1) / 2) + 1 ∧
    a ^ 2 = 24 * p * ((p + 3) / 6) + 1 ∧
    Even (a ^ 2 / (3 * p)) ∧
    a ^ 2 / (3 * p) = 8 * ((p + 3) / 6) ∧
    OMA.S_oeis_a208296.modd (3 * p) (a ^ 2) = 1 := by
  intro a k
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd' with h | h
    · omega
    · exact Nat.odd_iff.mp h
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  rcases (by omega : p % 6 = 1 ∨ p % 6 = 5) with h6 | h6
  · obtain ⟨t, rfl⟩ : ∃ t, p = 6 * t + 1 := ⟨p / 6, by omega⟩
    have ht : 1 ≤ t := by omega
    have hsq : (12 * t + 1) ^ 2 = 3 * (6 * t + 1) * (8 * t) + 1 := by ring
    have hA : a = 12 * t + 1 := by
      apply le_antisymm
      · apply Nat.sInf_le
        refine ⟨by omega, ⟨6 * t, by ring⟩, modEq_of_eq hsq, ?_, ?_⟩
        · exact not_modEq_of_lt (by omega) (by omega) (by omega)
        · exact not_modEq_of_lt (by omega) (by omega) (by omega)
      · refine le_csInf ⟨12 * t + 1, by omega, ⟨6 * t, by ring⟩, modEq_of_eq hsq,
          not_modEq_of_lt (by omega) (by omega) (by omega),
          not_modEq_of_lt (by omega) (by omega) (by omega)⟩ ?_
        rintro y ⟨hy0, ⟨r, hr⟩, hymod, hy1, _⟩
        by_contra hlt
        push Not at hlt
        obtain ⟨hc, _⟩ := cand (6 * t + 1) y hp h5 hy0 hymod (by omega)
        rcases hc with hc | hc | hc | hc
        · subst hc; exact hy1 rfl
        · omega
        · omega
        · omega
    have hk : k = 6 * t := by simp only [k, h6, if_true]; omega
    have hdiv : (12 * t + 1) ^ 2 / (3 * (6 * t + 1)) = 8 * t := div_eq (by omega) hsq
    have hq : (6 * t + 1 + 3) / 6 = t := by omega
    rw [hA, hk, hq, hdiv]
    refine ⟨by simp only [h6, if_true]; omega, ?_, by rw [hsq]; ring, ⟨4 * t, by ring⟩, rfl, ?_⟩
    · have : 6 * t * (6 * t + 1) / 2 = 3 * t * (6 * t + 1) :=
        Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
      rw [this, hsq]; ring
    · unfold OMA.S_oeis_a208296.modd
      rw [hdiv, if_pos ⟨4 * t, by ring⟩]
      exact mod_eq (by omega) hsq
  · obtain ⟨t, rfl⟩ : ∃ t, p = 6 * t + 5 := ⟨p / 6, by omega⟩
    have hsq : (12 * t + 11) ^ 2 = 3 * (6 * t + 5) * (8 * (t + 1)) + 1 := by ring
    have hA : a = 12 * t + 11 := by
      apply le_antisymm
      · apply Nat.sInf_le
        refine ⟨by omega, ⟨6 * t + 5, by ring⟩, modEq_of_eq hsq, ?_, ?_⟩
        · exact not_modEq_of_lt (by omega) (by omega) (by omega)
        · exact not_modEq_of_lt (by omega) (by omega) (by omega)
      · refine le_csInf ⟨12 * t + 11, by omega, ⟨6 * t + 5, by ring⟩, modEq_of_eq hsq,
          not_modEq_of_lt (by omega) (by omega) (by omega),
          not_modEq_of_lt (by omega) (by omega) (by omega)⟩ ?_
        rintro y ⟨hy0, ⟨r, hr⟩, hymod, hy1, _⟩
        by_contra hlt
        push Not at hlt
        obtain ⟨hc, h3d⟩ := cand (6 * t + 5) y hp h5 hy0 hymod (by omega)
        rcases hc with hc | hc | hc | hc
        · subst hc; exact hy1 rfl
        · omega
        · omega
        · have hy : y = 3 * (4 * t + 3) := by omega
          subst hy
          obtain ⟨c, hc'⟩ := h3d
          have e : (3 * (4 * t + 3)) ^ 2 = 9 * (4 * t + 3) ^ 2 := by ring
          rw [e] at hc'
          have hpos : 1 ≤ (4 * t + 3) ^ 2 := Nat.one_le_pow _ _ (by omega)
          generalize (4 * t + 3) ^ 2 = w at hc' hpos
          omega
    have h6' : ¬ (6 * t + 5) % 6 = 1 := by omega
    have hk : k = 6 * t + 5 := by simp only [k, if_neg h6']
    have hdiv : (12 * t + 11) ^ 2 / (3 * (6 * t + 5)) = 8 * (t + 1) := div_eq (by omega) hsq
    have hq : (6 * t + 5 + 3) / 6 = t + 1 := by omega
    rw [hA, hk, hq, hdiv]
    refine ⟨by simp only [if_neg h6']; omega, ?_, by rw [hsq]; ring, ⟨4 * (t + 1), by ring⟩, rfl, ?_⟩
    · have : (6 * t + 5) * (6 * t + 5 + 1) / 2 = (6 * t + 5) * (3 * t + 3) :=
        Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
      rw [this, hsq]; ring
    · unfold OMA.S_oeis_a208296.modd
      rw [hdiv, if_pos ⟨4 * (t + 1), by ring⟩]
      exact mod_eq (by omega) hsq

end OMAProofA208296

theorem OMA.solution : type_of% @OMA.S_oeis_a208296.main := by
  intro n hn
  have hp : (Nat.nth Nat.Prime (n + 1)).Prime := Nat.prime_nth_prime _
  have h5 : 5 ≤ Nat.nth Nat.Prime (n + 1) := by
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (show 2 ≤ n + 1 by omega)
    rwa [Nat.nth_prime_two_eq_five] at this
  exact OMAProofA208296.core _ hp h5
