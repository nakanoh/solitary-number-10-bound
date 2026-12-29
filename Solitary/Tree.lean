module

public import Solitary.Square
public import Solitary.Shape

/-!
# Sound proof rules for the factor tree

Each rule excludes every possible remainder. The numerical side conditions
in generated proofs are closed computations on natural numbers.
-/

@[expose] public section

open ArithmeticFunction ArithmeticFunction.sigma

namespace Solitary

def cap : ℕ := 10 ^ 80

/-- Numerator in lowest terms. -/
def required (d a : ℕ) : ℕ := 5 * a / (5 * a).gcd (9 * d)

theorem numerator_dvd {x y z r : ℕ} (hy : 0 < y) (h : x * z = y * r) :
    x / x.gcd y ∣ r := by
  have hg := Nat.gcd_pos_of_pos_right x hy
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left x y) hg).mpr
  rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right x y), ← h]
  exact Nat.dvd_mul_right _ _

/-- No remainder fits the inherited conditions and equation. -/
def Closed (d a : ℕ) : Prop :=
  ∀ r : ℕ, 0 < d → 0 < r → IsSquare r → (¬ 3 ∣ r) → d.Coprime r →
    d * r ≤ cap → 5 * a * σ 1 r = 9 * d * r → False

theorem excess (d a : ℕ) (h : decide (9 * d < 5 * a) = true) : Closed d a := by
  intro r _ hr _ _ _ _ he
  exact (Nat.lt_irrefl (9 * d * r)) <| calc
    9 * d * r < 5 * a * r := Nat.mul_lt_mul_of_pos_right (of_decide_eq_true h) hr
    _ ≤ 5 * a * σ 1 r := Nat.mul_le_mul_left _ (sigma_ge hr)
    _ = 9 * d * r := he

theorem basic (d a : ℕ)
    (h : decide (1 < d.gcd (required d a) ∨ cap < d * required d a) = true) :
    Closed d a := by
  intro r hd hr _ _ hc hb he
  have hm : required d a ∣ r := numerator_dvd (Nat.mul_pos (by decide) hd) he
  rcases of_decide_eq_true h with h | h
  · rw [(hc.of_dvd_right hm).gcd_eq_one] at h
    exact (Nat.lt_irrefl 1) h
  · exact Nat.not_lt_of_ge ((Nat.mul_le_mul_left d (Nat.le_of_dvd hr hm)).trans hb) h

theorem three (d a : ℕ) (h : required d a % 3 = 0) : Closed d a := by
  intro r hd _ _ h3 _ _ he
  exact h3 ((Nat.dvd_of_mod_eq_zero h).trans (numerator_dvd (Nat.mul_pos (by decide) hd) he))

/-- Index each lift by its current mandatory divisor. A duplicate prime
cannot supply a second odd valuation after its first lift. -/
def TooLarge (d m : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → IsSquare r → m ∣ r → d * r ≤ cap → False

theorem beyond (d m : ℕ) (h : decide (cap < d * m) = true) : TooLarge d m := by
  intro r hr _ hm hb
  exact Nat.not_lt_of_ge ((Nat.mul_le_mul_left d (Nat.le_of_dvd hr hm)).trans hb)
    (of_decide_eq_true h)

theorem raiseOnce (d m p f u : ℕ) (hp : Nat.Prime p)
    (h : decide (f % 2 = 1 ∧ u % p ≠ 0 ∧ m = p ^ f * u) = true)
    (tail : TooLarge d (m * p)) : TooLarge d m := by
  intro r hr hs hm hb
  obtain ⟨hf, hu, he⟩ := of_decide_eq_true h
  exact tail r hr hs (lift hr hs hp hf (mt Nat.mod_eq_zero_of_dvd hu) he hm) hb

theorem lift0 (d a : ℕ) (h : TooLarge d (required d a)) : Closed d a := by
  intro r hd hr hs _ _ hb he
  exact h r hr hs (numerator_dvd (Nat.mul_pos (by decide) hd) he) hb

def geom (p e : ℕ) : ℕ := (p ^ (e + 1) - 1) / (p - 1)

/-- Cover every feasible even exponent starting at the lower endpoint k. -/
def Cases (d a p u k : ℕ) : Prop :=
  ∀ e : ℕ, 0 < p → k % 2 = 0 → k ≤ e → e % 2 = 0 → d * p ^ e * u ≤ cap →
    Closed (d * p ^ e) (a * geom p e)

theorem stop (d a p u k : ℕ) (h : decide (cap < d * p ^ k * u) = true) :
    Cases d a p u k := by
  intro e hp _ hke _ hb
  have hl := Nat.mul_le_mul_right u (Nat.mul_le_mul_left d (Nat.pow_le_pow_right hp hke))
  exact (Nat.not_lt_of_ge (hl.trans hb) (of_decide_eq_true h)).elim

theorem step (d a p u k : ℕ) (here : Closed (d * p ^ k) (a * geom p k))
    (tail : Cases d a p u (k + 2)) : Cases d a p u k := by
  intro e hp hk hke he hb
  by_cases h : e = k
  · subst e
    exact here
  · exact tail e hp (by omega) (by omega) he hb

theorem split (d a p f u : ℕ) (hp : Nat.Prime p)
    (h : decide (0 < f ∧ u % p ≠ 0 ∧ required d a = p ^ f * u) = true)
    (children : Cases d a p u (f + f % 2)) : Closed d a := by
  intro r hd hr hs h3 hc hb he
  obtain ⟨_, hu, hm⟩ := of_decide_eq_true h
  have hreq : required d a ∣ r := numerator_dvd (Nat.mul_pos (by decide) hd) he
  rw [hm] at hreq
  obtain ⟨e, t, hfe, heven, hrt, hpt, hut, ht⟩ :=
    extract hr hs hp (mt Nat.mod_eq_zero_of_dvd hu) hreq
  subst r
  rw [← Nat.mul_assoc] at hb
  have ht0 := Nat.pos_of_mul_pos_left hr
  have hw := (Nat.mul_le_mul_left (d * p ^ e) (Nat.le_of_dvd ht0 hut)).trans hb
  have hchild := children e hp.pos (by omega) (by omega) heven hw
  have hcop := (hp.coprime_iff_not_dvd.mpr hpt).pow_left e
  have htdiv := Nat.dvd_mul_left t (p ^ e)
  refine hchild t (Nat.mul_pos hd (Nat.pow_pos hp.pos)) ht0 ht
    (fun h => h3 (h.trans htdiv)) ((hc.of_dvd_right htdiv).mul_left hcop) hb ?_
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply_prime_pow hp,
    Nat.geomSum_eq hp.two_le] at he
  unfold geom
  simpa only [Nat.mul_assoc] using he

end Solitary
