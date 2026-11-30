import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2

/- Following H. Cohen, Number Theory II, Section 10.5, bound the Dedekind zeta series by assigning each prime ideal above a rational prime a distinct slot among the field degree many coordinates. -/

/- Prime ideal factors and their absolute norms in a number field. -/

open IsDedekindDomain UniqueFactorizationMonoid
open scoped NumberField

namespace OMA.E90Zeta

variable {F : Type*} [Field F] [NumberField F]

noncomputable def idealFactors (I : Ideal (𝓞 F)) : Multiset (HeightOneSpectrum (𝓞 F)) :=
  (normalizedFactors I).attach.map fun P =>
    HeightOneSpectrum.ofPrime (prime_of_normalized_factor P.val P.property)

theorem idealFactors_map_asIdeal (I : Ideal (𝓞 F)) :
    (idealFactors I).map HeightOneSpectrum.asIdeal = normalizedFactors I := by
  rw [idealFactors, Multiset.map_map]
  exact Multiset.attach_map_val _

theorem idealFactors_prod {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ((idealFactors I).map HeightOneSpectrum.asIdeal).prod = I := by
  rw [idealFactors_map_asIdeal]
  exact Ideal.prod_normalizedFactors_eq_self hI

theorem absNorm_eq_prod_idealFactors {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    Ideal.absNorm I = ((idealFactors I).map fun P => Ideal.absNorm P.asIdeal).prod := by
  calc
    Ideal.absNorm I = Ideal.absNorm ((idealFactors I).map HeightOneSpectrum.asIdeal).prod :=
      congrArg Ideal.absNorm (idealFactors_prod hI).symm
    _ = _ := by rw [map_multiset_prod, Multiset.map_map]; rfl

end OMA.E90Zeta

namespace OMA.E90Zeta

structure FactorLabels (P : Type*) (d : ℕ) where
  base : P → ℕ
  slot : P → Fin d
  exponent : P → ℕ
  prime : ∀ a, (base a).Prime
  positive : ∀ a, 0 < exponent a
  separates : Function.Injective (fun a => (base a, slot a))

namespace FactorLabels
variable {P : Type*} {d : ℕ} (L : FactorLabels P d)

def encode (m : Multiset P) (i : Fin d) : ℕ :=
  (m.map (fun a => if L.slot a = i then (L.base a)^(L.exponent a) else 1)).prod

theorem encode_pos (m : Multiset P) (i : Fin d) : 0 < L.encode m i := by
  induction m using Multiset.induction_on with
  | empty => simp [encode]
  | cons x m ih =>
    simp only [encode,Multiset.map_cons,Multiset.prod_cons]
    apply Nat.mul_pos _ ih
    split
    · exact pow_pos (L.prime x).pos _
    · decide

theorem prod_encode (m : Multiset P) :
    (∏ i, L.encode m i) = (m.map (fun a => (L.base a)^(L.exponent a))).prod := by
  induction m using Multiset.induction_on with
  | empty => simp [encode]
  | cons x m ih =>
    simp only [encode,Multiset.map_cons,Multiset.prod_cons,Finset.prod_mul_distrib]
    change (∏ i : Fin d, if L.slot x = i then (L.base x) ^ L.exponent x else 1) *
      (∏ i, L.encode m i) = _ * _
    simp [ih]

theorem factorization_encode [DecidableEq P] (m : Multiset P) (a : P) :
    (L.encode m (L.slot a)).factorization (L.base a) = L.exponent a * m.count a := by
  induction m using Multiset.induction_on with
  | empty => simp [encode]
  | cons x m ih =>
    rw [show L.encode (x ::ₘ m) (L.slot a) = (if L.slot x = L.slot a then (L.base x) ^ L.exponent x else 1) * L.encode m (L.slot a) by simp [encode]]
    by_cases same : x=a
    · subst x
      rw [if_pos rfl,Nat.factorization_mul (pow_ne_zero _ (L.prime a).ne_zero)
        (L.encode_pos m _).ne', Finsupp.add_apply, (L.prime a).factorization_pow]
      simp [ih,Nat.mul_add,Nat.mul_succ,Nat.add_comm]
    · have cnt : (x ::ₘ m).count a = m.count a := by simp [same,Ne.symm same]
      rw [cnt,←ih]
      by_cases label : L.slot x = L.slot a
      · have different : L.base x ≠ L.base a := fun eq => same (L.separates (Prod.ext eq label))
        rw [if_pos label,Nat.factorization_mul (pow_ne_zero _ (L.prime x).ne_zero)
          (L.encode_pos m _).ne',Finsupp.add_apply,(L.prime x).factorization_pow]
        simp [different,Ne.symm different]
      · simp [label]

theorem encode_injective : Function.Injective L.encode := by
  classical
  intro m z h
  apply Multiset.ext.mpr
  intro a
  have q := congrArg (fun f : Fin d → ℕ => (f (L.slot a)).factorization (L.base a)) h
  change (L.encode m (L.slot a)).factorization (L.base a) =
    (L.encode z (L.slot a)).factorization (L.base a) at q
  rw [L.factorization_encode,L.factorization_encode] at q
  exact Nat.eq_of_mul_eq_mul_left (L.positive a) q

end FactorLabels
end OMA.E90Zeta

namespace OMA.E90

open NumberField Ideal

abbrev PrimeIdeal (F : Type*) [Field F] [NumberField F] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 F)

variable {F : Type*} [Field F] [NumberField F]

private theorem below_exists (P : PrimeIdeal F) :
    ∃ p : ℕ, p.Prime ∧ P.asIdeal.under ℤ = Ideal.span {(p : ℤ)} :=
  (Ideal.isPrime_int_iff.mp (P.isPrime.under ℤ)).resolve_left
    (P.asIdeal.under_ne_bot ℤ P.ne_bot)

noncomputable def primeBelow (P : PrimeIdeal F) : ℕ := (below_exists P).choose

theorem primeBelow_prime (P : PrimeIdeal F) : (primeBelow P).Prime :=
  (below_exists P).choose_spec.1

theorem primeBelow_eq (P : PrimeIdeal F) :
    P.asIdeal.under ℤ = Ideal.span {((primeBelow P) : ℤ)} :=
  (below_exists P).choose_spec.2

private theorem span_prime_ne_bot {p : ℕ} (hp : p.Prime) :
    Ideal.span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero

private theorem span_prime_max {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (Nat.prime_iff_prime_int.mp hp).ne_zero).mpr
    (Nat.prime_iff_prime_int.mp hp)).isMaximal (span_prime_ne_bot hp)

private noncomputable abbrev above (F : Type*) [Field F] [NumberField F] (p : ℕ) :=
  IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 F)

private theorem prime_mem_over (P : PrimeIdeal F) : P.asIdeal ∈ above F (primeBelow P) := by
  let _ := span_prime_max (primeBelow_prime P)
  exact (IsDedekindDomain.mem_primesOverFinset_iff (span_prime_ne_bot (primeBelow_prime P)) _).mpr
    ⟨P.isPrime, ⟨(primeBelow_eq P).symm⟩⟩

private theorem bound_over (p : ℕ) (hp : p.Prime) :
    (above F p).card ≤ Module.finrank ℚ F := by
  let _ := span_prime_max hp
  have hq := span_prime_ne_bot hp
  exact Ideal.card_primesOverFinset_le_finrank (𝓞 F) ℚ F hq

private noncomputable def embedOver (p : ℕ) (hp : p.Prime) :
    ↥(above F p) ↪ Fin (Module.finrank ℚ F) :=
  (Fintype.equivFin _).toEmbedding.trans <|
    Fin.castLEEmb (by rw [Fintype.card_coe (above F p)]; exact bound_over p hp)

noncomputable def slot (P : PrimeIdeal F) : Fin (Module.finrank ℚ F) :=
  embedOver (primeBelow P) (primeBelow_prime P) ⟨P.asIdeal,prime_mem_over P⟩

private theorem eq_of_equal_slots {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {P Q : Ideal (𝓞 F)} (hP : P ∈ above F p) (hQ : Q ∈ above F q)
    (eq : p = q) (hs : embedOver p hp ⟨P,hP⟩ = embedOver q hq ⟨Q,hQ⟩) : P = Q := by
  subst q
  exact congrArg Subtype.val ((embedOver p hp).injective hs)

theorem slot_joint_injective :
    Function.Injective (fun P : PrimeIdeal F => (primeBelow P, slot P)) := by
  intro P Q h
  exact IsDedekindDomain.HeightOneSpectrum.ext
    (eq_of_equal_slots (primeBelow_prime P) (primeBelow_prime Q)
      (prime_mem_over P) (prime_mem_over Q) (congrArg Prod.fst h) (congrArg Prod.snd h))

noncomputable def normExponent (P : PrimeIdeal F) : ℕ :=
  (Ideal.span {((primeBelow P) : ℤ)}).inertiaDeg' P.asIdeal

theorem normExponent_pos (P : PrimeIdeal F) : 0 < normExponent P := by
  let _ : P.asIdeal.IsPrime := P.isPrime
  let _ : P.asIdeal.LiesOver (Ideal.span {((primeBelow P) : ℤ)}) := ⟨(primeBelow_eq P).symm⟩
  let _ := span_prime_max (primeBelow_prime P)
  exact Nat.pos_of_ne_zero (Ideal.inertiaDeg'_ne_zero _ _)

theorem absNorm_eq_prime_pow (P : PrimeIdeal F) :
    Ideal.absNorm P.asIdeal = primeBelow P ^ normExponent P := by
  let _ : P.asIdeal.LiesOver (Ideal.span {((primeBelow P) : ℤ)}) := ⟨(primeBelow_eq P).symm⟩
  exact Ideal.absNorm_eq_pow_inertiaDeg' P.asIdeal (primeBelow_prime P)

end OMA.E90

open IsDedekindDomain
open scoped NumberField
namespace OMA.E90Zeta

theorem normEmbeddings (F : Type*) [Field F] [NumberField F] (n : ℕ) (hn : 0 < n) :
    Nonempty ({I : Ideal (𝓞 F) // Ideal.absNorm I = n} ↪
      {x : Fin (Module.finrank ℚ F) → ℕ // (∀ i, 0 < x i) ∧ ∏ i, x i = n}) := by
  classical
  let L : FactorLabels (HeightOneSpectrum (𝓞 F)) (Module.finrank ℚ F) :=
    ⟨E90.primeBelow, E90.slot, E90.normExponent, E90.primeBelow_prime,
     E90.normExponent_pos, E90.slot_joint_injective⟩
  have nn (I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n}) : I.val ≠ ⊥ := by
    intro h
    have q := I.property
    rw [h, Ideal.absNorm_bot] at q
    omega
  refine ⟨⟨fun I => ⟨L.encode (idealFactors I.val), L.encode_pos _, ?_⟩, ?_⟩⟩
  · apply Eq.trans _ I.property
    rw [L.prod_encode, absNorm_eq_prod_idealFactors (nn I)]
    simp_rw [E90.absNorm_eq_prime_pow]
    rfl
  · intro I J eq
    apply Subtype.ext
    have h := L.encode_injective (congrArg Subtype.val eq)
    exact (idealFactors_prod (nn I)).symm.trans
      ((congrArg (fun m : Multiset (HeightOneSpectrum (𝓞 F)) => (m.map HeightOneSpectrum.asIdeal).prod) h).trans
        (idealFactors_prod (nn J)))

end OMA.E90Zeta

noncomputable section
namespace OMA.E90Bounds

open Finset NumberField
open scoped BigOperators

private theorem zeta_series {t : ℝ} (ht : 0 < t) :
    (riemannZeta (1+(t:ℂ))).re = ∑' n : ℕ, (n:ℝ)^(-(1+t)) := by
  have hsum : riemannZeta (1+(t:ℂ)) = ((∑' n : ℕ, (n:ℝ)^(-(1+t)) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using ht), Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    exact one_div _
  exact congrArg Complex.re hsum

private theorem dedekind_series (F : Type*) [Field F] [NumberField F] {t : ℝ} (ht : 0 < t) :
    (dedekindZeta F (1+(t:ℂ))).re =
      ∑' n : ℕ, (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) * (n:ℝ)^(-(1+t)) := by
  suffices h : dedekindZeta F (1+(t:ℂ)) =
      ((∑' n : ℕ, (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) *
        (n:ℝ)^(-(1+t)) : ℝ) : ℂ) from congrArg Complex.re h
  rw [dedekindZeta, LSeries, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [LSeries.term_def]
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow (show -t + -1 ≠ 0 by linarith)]
  · rw [if_neg hn, Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    exact div_eq_mul_inv _ _

private theorem boxed_card {A : Type*} {d n N : ℕ} (hn : 0 < n) (hb : n < N)
    (emb : A ↪ {x : Fin d → ℕ // (∀ i, 0 < x i) ∧ ∏ i, x i = n}) :
    Nat.card A ≤ ((Fintype.piFinset fun _ : Fin d => range N).filter
      (fun x => ∏ i, x i = n)).card := by
  classical
  let B := Fintype.piFinset fun _ : Fin d => range N
  let T := B.filter fun x => ∏ i, x i = n
  let f : A → T := fun a =>
    ⟨(emb a).val, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by
      have hd := dvd_prod_of_mem (emb a).val (mem_univ i)
      rw [(emb a).property.2] at hd
      exact mem_range.mpr ((Nat.le_of_dvd hn hd).trans_lt hb), (emb a).property.2⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    exact emb.injective (Subtype.ext (congrArg (fun z : T => z.val) h))
  change Nat.card A ≤ T.card
  calc
    Nat.card A ≤ Nat.card T := Nat.card_le_card_of_injective f hf
    _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem box_series {d : ℕ} (A : ℕ → Type*) (emb : ∀ n : ℕ, 0 < n →
    Nonempty (A n ↪ {x : Fin d → ℕ // (∀ i, 0 < x i) ∧ ∏ i, x i = n}))
    {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (Nat.card (A n) : ℝ) * (n:ℝ)^(-(1+t))) ≤
      (∑' n : ℕ, (n:ℝ)^(-(1+t)))^d := by
  classical
  let w := fun n : ℕ => (n:ℝ)^(-(1+t))
  have hw (n : ℕ) : 0 ≤ w n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hs : Summable w := Real.summable_nat_rpow.mpr (by linarith)
  change (∑' n, (Nat.card (A n) : ℝ) * w n) ≤ (∑' n, w n)^d
  apply Real.tsum_le_of_sum_range_le (fun n => mul_nonneg (Nat.cast_nonneg _) (hw n))
  intro N
  let B := Fintype.piFinset fun _ : Fin d => range N
  let p := fun x : Fin d → ℕ => ∏ i, x i
  have hprod (x : Fin d → ℕ) (u : Finset (Fin d)) :
      w (∏ i ∈ u, x i) = ∏ i ∈ u, w (x i) := by
    induction u using Finset.induction_on with
    | empty => simp [w]
    | insert i u hi ih =>
      rw [prod_insert hi, prod_insert hi, ← ih]
      simp only [w, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  calc
    ∑ n ∈ range N, (Nat.card (A n) : ℝ) * w n ≤
        ∑ n ∈ range N, ∑ x ∈ B.filter (fun x => p x = n), w (p x) := by
      apply sum_le_sum
      intro n hn
      have hsum : (∑ x ∈ B.filter (fun x => p x = n), w (p x)) =
          ((B.filter fun x => p x = n).card : ℝ) * w n := by
        calc
          _ = ∑ x ∈ B.filter (fun x => p x = n), w n :=
            sum_congr rfl fun _ hx => congrArg w (mem_filter.mp hx).2
          _ = _ := by simp
      rw [hsum]
      by_cases hp : 0 < n
      · apply mul_le_mul_of_nonneg_right _ (hw _)
        exact_mod_cast boxed_card hp (mem_range.mp hn) (emb n hp).some
      · have : n = 0 := by omega
        subst n
        simp [w, Real.zero_rpow (show -t + -1 ≠ 0 by linarith)]
    _ ≤ ∑ x ∈ B, w (p x) :=
      sum_fiberwise_le_sum_of_sum_fiber_nonneg fun _ _ => sum_nonneg fun x _ => hw (p x)
    _ = ∑ x ∈ B, ∏ i, w (x i) := sum_congr rfl fun x _ => hprod x univ
    _ = (∑ n ∈ range N, w n)^d := (Finset.sum_pow' (range N) w d).symm
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun i _ => hw i) (hs.sum_le_tsum _ (fun i _ => hw i)) d

theorem dedekind_le_of_norm_embeddings (F : Type*) [Field F] [NumberField F]
    (emb : ∀ n : ℕ, 0 < n → Nonempty
      ({I : Ideal (𝓞 F) // Ideal.absNorm I = n} ↪
       {x : Fin (Module.finrank ℚ F) → ℕ // (∀ i, 0 < x i) ∧ ∏ i, x i = n}))
    {t : ℝ} (ht : 0 < t) :
    (dedekindZeta F (1+(t:ℂ))).re ≤ (riemannZeta (1+(t:ℂ))).re ^ Module.finrank ℚ F := by
  rw [dedekind_series F ht, zeta_series ht]
  exact box_series _ emb ht

end OMA.E90Bounds

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2.H2 := by
  intro F _ _ _ t ht
  exact OMA.E90Bounds.dedekind_le_of_norm_embeddings F (OMA.E90Zeta.normEmbeddings F) ht
