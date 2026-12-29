module

public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Data.ZMod.Basic

/-! Verification of a Pratt certificate via the Lucas primality criterion. -/

public section

namespace Solitary.Pratt

/-- Strip one hexadecimal digit per step. Depth affects efficiency only. -/
@[expose] def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, n => a ^ n % p
  | k + 1, n => ((residue p a k (n / 16)) ^ 16 * a ^ (n % 16)) % p

theorem cast_residue (p a k n : ℕ) :
    (residue p a k n : ZMod p) = (a : ZMod p) ^ n := by
  induction k generalizing n with
  | zero => rw [residue, ZMod.natCast_mod, Nat.cast_pow]
  | succ k ih =>
    rw [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ih,
      ← pow_mul, ← pow_add, Nat.div_add_mod']

theorem residue_iff (p a k n : ℕ) :
    residue p a k n = 1 % p ↔ (a : ZMod p) ^ n = 1 := by
  have h : residue p a k n % p = residue p a k n := by
    cases k <;> rw [residue, Nat.mod_mod]
  rw [← cast_residue p a k n, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', h]

/-- Proofs for the factors are references to earlier nodes in the certificate. -/
inductive Factors : List ℕ → Prop
  | nil : Factors []
  | cons {q : ℕ} {qs : List ℕ} (hq : q.Prime) (hs : Factors qs) : Factors (q :: qs)

theorem Factors.mem {q : ℕ} {qs : List ℕ} (hs : Factors qs)
    (hq : q.Prime) (hd : q ∣ qs.prod) : q ∈ qs := by
  induction hs with
  | nil => exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | @cons p ps hp _ ih =>
    rw [List.prod_cons] at hd
    rw [List.mem_cons]
    exact (hq.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq hq hp).mp ih

/-- All checks here reduce to arithmetic on naturals. -/
@[expose] def check (p a k : ℕ) (qs : List ℕ) : Bool :=
  (qs.prod == p - 1) && (residue p a k (p - 1) == 1 % p) &&
    qs.all (fun q => residue p a k ((p - 1) / q) != 1 % p)

theorem prime (p a k : ℕ) {qs : List ℕ} (hs : Factors qs) (h : check p a k qs = true) :
    p.Prime := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at h
  apply lucas_primality p (a : ZMod p) ((residue_iff ..).mp h.1.2)
  intro q hq hd
  rw [← h.1.1] at hd
  exact mt (residue_iff ..).mpr (h.2 q (hs.mem hq hd))

end Solitary.Pratt
