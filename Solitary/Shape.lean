module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Solitary.Primes

/-!
A possible friend of ten is a square and has no factor three.
The divisor sums and comparisons here all use natural numbers.
-/

@[expose] public section

namespace Solitary

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem sigma_ge {n : ℕ} (hn : 0 < n) : n ≤ σ 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) (n.mem_divisors_self hn.ne')

theorem sigma_pow {p i : ℕ} (hp : p.Prime) :
    σ 1 (p ^ i) = (p ^ (i + 1) - 1) / (p - 1) := by
  rw [sigma_one_apply_prime_pow hp, Nat.geomSum_eq hp.two_le]

theorem sigma10 : σ 1 10 = 18 := by
  change σ 1 (2 ^ 1 * 5 ^ 1) = 18
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide),
    sigma_pow Nat.prime_two, sigma_pow Nat.prime_five]
  decide

/-- Each divisor of d, multiplied by k, divides dk. For k > 1 the image misses 1. -/
theorem scaled_sigma_lt {d k : ℕ} (hn : 0 < d * k) (hk : k ≠ 1) :
    σ 1 d * k < σ 1 (d * k) := by
  have hk0 : k ≠ 0 := fun h => hn.ne' (by rw [h, Nat.mul_zero])
  rw [sigma_one_apply, sigma_one_apply, Finset.sum_mul,
    ← Finset.sum_image (f := fun i => i) (mul_left_injective₀ hk0).injOn]
  refine Finset.sum_lt_sum_of_subset ?_ (Nat.one_mem_divisors.mpr hn.ne') ?_
    (by decide) (fun _ _ _ => Nat.zero_le _)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hi).1 (dvd_refl k), hn.ne'⟩
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact hk (Nat.dvd_one.mp ⟨i, hi.symm.trans (Nat.mul_comm i k)⟩)

theorem divisor_lt {n d : ℕ} (hn : 0 < n) (he : 5 * σ 1 n = 9 * n)
    (hd : d ∣ n) (hne : n ≠ d) : 5 * σ 1 d < 9 * d := by
  obtain ⟨k, rfl⟩ := hd
  have h := Nat.mul_lt_mul_of_pos_left (scaled_sigma_lt hn (fun h => hne (by rw [h, mul_one])))
    (show 0 < 5 by decide)
  rw [he, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem no_excess {n d : ℕ} (hn : 0 < n) (he : 5 * σ 1 n = 9 * n)
    (hd : d ∣ n) (hx : 5 * σ 1 d > 9 * d) : False := by
  by_cases h : n = d
  · exact hx.ne (h ▸ he).symm
  exact (divisor_lt hn he hd h).not_ge hx.le

/-- All divisors are odd. Their sum is odd, so their count is odd too.
The product formula for that count forces all prime exponents to be even. -/
theorem square_of_odd {n : ℕ} (hn : 0 < n) (h2 : ¬ 2 ∣ n)
    (he : 5 * σ 1 n = 9 * n) : IsSquare n := by
  have hpar : σ 1 n % 2 = n.divisors.card % 2 := by
    rw [sigma_one_apply, Finset.sum_nat_mod]
    have hsum : (∑ i ∈ n.divisors, i % 2) = ∑ _i ∈ n.divisors, 1 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have : ¬ 2 ∣ i := fun hd => h2 (dvd_trans hd (Nat.mem_divisors.mp hi).1)
      omega
    rw [hsum]
    simp
  have hodd : ¬ 2 ∣ n.divisors.card := by omega
  rw [Nat.card_divisors hn.ne'] at hodd
  refine Nat.isSquare_iff_even_factorization.mpr ?_
  intro p hp
  by_cases hd : p ∣ n
  · have hp' := Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩
    have hu : ¬ 2 ∣ n.factorization p + 1 := fun h => hodd
      (dvd_trans h (Finset.dvd_prod_of_mem (fun q => n.factorization q + 1) hp'))
    rw [Nat.even_iff]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Even.zero

theorem square_prime_dvd {p n : ℕ} (hp : p.Prime) (hs : IsSquare n) (hd : p ∣ n) :
    p ^ 2 ∣ n := by
  obtain ⟨r, rfl⟩ := hs
  have hr := (hp.dvd_mul.mp hd).elim id id
  rw [pow_two]
  exact Nat.mul_dvd_mul hr hr

theorem sigma_mul {d k a b : ℕ} (hc : Nat.Coprime d k)
    (ha : σ 1 d = a) (hb : σ 1 k = b) : σ 1 (d * k) = a * b := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, ha, hb]

theorem compare_divisor {d a : ℕ} (ha : σ 1 d = a) (hb : 5 * a > 9 * d) :
    5 * σ 1 d > 9 * d := ha.symm ▸ hb

theorem excess34 : 5 * σ 1 (3 ^ 4 * 5 ^ 2) > 9 * (3 ^ 4 * 5 ^ 2) :=
  compare_divisor (sigma_mul (by decide) (sigma_pow Nat.prime_three)
    (sigma_pow Nat.prime_five)) (by decide)

theorem excess54 : 5 * σ 1 (3 ^ 2 * 5 ^ 4) > 9 * (3 ^ 2 * 5 ^ 4) :=
  compare_divisor (sigma_mul (by decide) (sigma_pow Nat.prime_three)
    (sigma_pow Nat.prime_five)) (by decide)

theorem excess13 : 5 * σ 1 (3 ^ 2 * 5 ^ 2 * 13 ^ 2) > 9 * (3 ^ 2 * 5 ^ 2 * 13 ^ 2) :=
  compare_divisor (sigma_mul (by decide) (sigma_mul (by decide)
    (sigma_pow Nat.prime_three) (sigma_pow Nat.prime_five)) (sigma_pow prime_13)) (by decide)

theorem exponent_two {n p : ℕ} (hn : 0 < n) (hs : IsSquare n) (hp : p.Prime)
    (h2 : p ^ 2 ∣ n) (h4 : ¬ p ^ 4 ∣ n) : n.factorization p = 2 := by
  have ht := Nat.isSquare_iff_even_factorization.mp hs p hp
  rw [Nat.even_iff] at ht
  rw [hp.pow_dvd_iff_le_factorization hn.ne'] at h2 h4
  omega

theorem no_three {n : ℕ} (hn : 0 < n) (hs : IsSquare n)
    (h5 : 5 ∣ n) (he : 5 * σ 1 n = 9 * n) : ¬ 3 ∣ n := by
  intro h3
  have h32 := square_prime_dvd Nat.prime_three hs h3
  have h52 := square_prime_dvd Nat.prime_five hs h5
  have h34 : ¬ 3 ^ 4 ∣ n := by
    intro h
    have hd := (show Nat.Coprime (3 ^ 4) (5 ^ 2) by decide).mul_dvd_of_dvd_of_dvd h h52
    exact no_excess hn he hd excess34
  have h54 : ¬ 5 ^ 4 ∣ n := by
    intro h
    have hd := (show Nat.Coprime (3 ^ 2) (5 ^ 4) by decide).mul_dvd_of_dvd_of_dvd h32 h
    exact no_excess hn he hd excess54
  have h35 : 3 ^ 2 * 5 ^ 2 ∣ n :=
    (show Nat.Coprime (3 ^ 2) (5 ^ 2) by decide).mul_dvd_of_dvd_of_dvd h32 h52
  have hexp : n.factorization 3 = 2 ∧ n.factorization 5 = 2 :=
    ⟨exponent_two hn hs Nat.prime_three h32 h34, exponent_two hn hs Nat.prime_five h52 h54⟩
  have h13s : 13 ∣ σ 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors hn.ne']
    have ht := Finset.dvd_prod_of_mem
      (fun p => ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i)
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn.ne'⟩)
    apply dvd_trans _ ht
    rw [hexp.1, Nat.geomSum_eq Nat.prime_three.two_le]
    decide
  have h13 : 13 ∣ n := by
    apply (show Nat.Coprime 13 9 by decide).dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_of_dvd_right h13s _
  have h132 := square_prime_dvd prime_13 hs h13
  have hd := (show Nat.Coprime (3 ^ 2 * 5 ^ 2) (13 ^ 2) by decide).mul_dvd_of_dvd_of_dvd h35 h132
  exact no_excess hn he hd excess13

theorem shape {n : ℕ} (hn : 0 < n) (hne : n ≠ 10) (he : 5 * σ 1 n = 9 * n) :
    IsSquare n ∧ ¬ 3 ∣ n := by
  have h5 : 5 ∣ n := by omega
  have h2 : ¬ 2 ∣ n := by
    intro h
    have hd : 10 ∣ n := (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd h h5
    have hlt := divisor_lt hn he hd hne
    rw [sigma10] at hlt
    omega
  have hs := square_of_odd hn h2 he
  exact ⟨hs, no_three hn hs h5 he⟩

end Solitary
