module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

namespace Solitary

/-- Split the *whole* power of `p` out of a positive square. The part `u` of the
mandatory divisor that is coprime to `p` must divide the new remainder. -/
theorem extract {r p f u : ℕ} (hr : 0 < r) (hs : IsSquare r) (hp : Nat.Prime p)
    (hu : ¬ p ∣ u) (hm : p ^ f * u ∣ r) :
    ∃ e t : ℕ, f ≤ e ∧ e % 2 = 0 ∧ r = p ^ e * t ∧ ¬ p ∣ t ∧ u ∣ t ∧ IsSquare t := by
  obtain ⟨x, hx⟩ := hs
  have hx0 : x ≠ 0 := by
    intro h
    rw [hx, h, Nat.zero_mul] at hr
    exact Nat.lt_irrefl _ hr
  obtain ⟨j, y, hy, hxy⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx0 p hp.ne_one
  have he : r = p ^ (j + j) * (y * y) := by
    rw [hx, hxy, Nat.mul_mul_mul_comm, Nat.pow_add]
  have hn : ¬ p ∣ y * y := fun h => (hp.dvd_mul.mp h).elim hy hy
  rw [he] at hm
  refine ⟨j + j, y * y, ?_, by omega, he, hn, ?_, y, rfl⟩
  · by_contra h
    have hd : p ^ (j + j + 1) ∣ p ^ (j + j) * (y * y) :=
      (Nat.pow_dvd_pow p (show j + j + 1 ≤ f by omega)).trans
        ((dvd_mul_right _ _).trans hm)
    rw [Nat.pow_succ] at hd
    exact hn (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp.pos) hd)
  · exact ((hp.coprime_iff_not_dvd.mpr hu).pow_left _).symm.dvd_of_dvd_mul_left
      ((dvd_mul_left _ _).trans hm)

/-- An odd mandatory exponent requires at least one additional copy of `p`.
The conclusion can be used again with the enlarged divisor. -/
theorem lift {r m p f u : ℕ} (hr : 0 < r) (hs : IsSquare r) (hp : Nat.Prime p)
    (hodd : f % 2 = 1) (hu : ¬ p ∣ u) (hf : m = p ^ f * u) (hm : m ∣ r) :
    m * p ∣ r := by
  rw [hf] at hm ⊢
  obtain ⟨e, t, hfe, he, hr', _, hut, _⟩ := extract hr hs hp hu hm
  rw [hr', Nat.mul_right_comm, ← Nat.pow_succ]
  exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p (by omega)) hut

end Solitary
